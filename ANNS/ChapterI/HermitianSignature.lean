module

public import ANNS.ChapterI.LorentzHermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # ANNS I.2.4: the eigenvalue-sign entrance

We construct the Lorentz coordinates from a diagonal Hermitian form with one
positive coefficient and all other coefficients negative. The spectral theorem
then supplies those diagonal coordinates for a Hermitian representing matrix.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder

namespace ANNS.HermitianSignature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def diagonalForm (lam : ι → ℝ) (x y : ι → ℂ) : ℂ :=
  ∑ i, (lam i : ℂ) * x i * star (y i)

/-- The negative component includes a zero at the positive index, avoiding arbitrary reindexing. -/
noncomputable def lorentzCoordinates (lam : ι → ℝ) (j : ι) (x : ι → ℂ) :
    ℂ × EuclideanSpace ℂ ι :=
  ((Real.sqrt (lam j) : ℂ) * x j,
    WithLp.toLp 2 (fun i => if i = j then 0 else (Real.sqrt (-lam i) : ℂ) * x i))

theorem scaled_inner (r : ℝ) (hr : 0 ≤ r) (x y : ℂ) :
    inner ℂ ((Real.sqrt r : ℂ) * y) ((Real.sqrt r : ℂ) * x) = (r : ℂ) * x * star y := by
  rw [RCLike.inner_apply]
  simp only [map_mul, RCLike.star_def, Complex.conj_ofReal]
  calc
    (Real.sqrt r : ℂ) * x * ((Real.sqrt r : ℂ) * star y) =
      ((Real.sqrt r : ℂ)^2) * x * star y := by ring
    _ = (r : ℂ) * x * star y := by rw [← Complex.ofReal_pow, Real.sq_sqrt hr]

theorem diagonalForm_eq_lorentz (lam : ι → ℝ) (j : ι) (hj : 0 < lam j)
    (hn : ∀ i, i ≠ j → lam i < 0) (x y : ι → ℂ) :
    diagonalForm lam x y = ChapterI.lorentzForm (lorentzCoordinates lam j x)
      (lorentzCoordinates lam j y) := by
  unfold ChapterI.lorentzForm lorentzCoordinates
  simp only [scaled_inner _ hj.le, PiLp.inner_apply]
  have hneg : ∀ i, inner ℂ (if i = j then 0 else (Real.sqrt (-lam i) : ℂ) * y i)
      (if i = j then 0 else (Real.sqrt (-lam i) : ℂ) * x i) =
      if i = j then 0 else -((lam i : ℂ) * x i * star (y i)) := by
    intro i
    by_cases hi : i = j
    · simp [hi]
    · simp only [ite_eq_right hi]
      rw [scaled_inner _ (neg_nonneg.mpr (hn i hi).le)]
      push_cast
      ring
  simp_rw [hneg]
  rw [show (∑ i, if i = j then (0 : ℂ) else -((lam i : ℂ) * x i * star (y i))) =
      -(∑ i, if i = j then 0 else (lam i : ℂ) * x i * star (y i)) by
        simp only [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp]
  rw [sub_neg_eq_add]
  unfold diagonalForm
  calc
    (∑ i, (lam i : ℂ) * x i * star (y i)) =
        (∑ i, if i = j then (lam i : ℂ) * x i * star (y i) else 0) +
        (∑ i, if i = j then 0 else (lam i : ℂ) * x i * star (y i)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = _ := by simp

omit [Fintype ι] in
theorem lorentzCoordinates_eq_zero_iff (lam : ι → ℝ) (j : ι) (hj : 0 < lam j)
    (hn : ∀ i, i ≠ j → lam i < 0) (x : ι → ℂ) :
    lorentzCoordinates lam j x = 0 ↔ x = 0 := by
  constructor
  · intro hz
    funext i
    by_cases hi : i = j
    · subst i
      have hh := congrArg Prod.fst hz
      change (Real.sqrt (lam j) : ℂ) * x j = 0 at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (Real.sqrt_pos.mpr hj).ne')
    · have hh := congrArg (fun z : ℂ × EuclideanSpace ℂ ι => z.2 i) hz
      change (if i = j then 0 else (Real.sqrt (-lam i) : ℂ) * x i) = 0 at hh
      rw [ite_eq_right hi] at hh
      exact (mul_eq_zero.mp hh).resolve_left
        (by exact_mod_cast (Real.sqrt_pos.mpr (neg_pos.mpr (hn i hi))).ne')
  · intro hx
    apply Prod.ext
    · simp [hx, lorentzCoordinates]
    · ext i
      simp [hx, lorentzCoordinates]

theorem diagonal_orthogonal_negative (lam : ι → ℝ) (j : ι) (hj : 0 < lam j)
    (hn : ∀ i, i ≠ j → lam i < 0) (A D : ι → ℂ)
    (hA : 0 < (diagonalForm lam A A).re) (hAD : diagonalForm lam A D = 0) :
    (diagonalForm lam D D).re ≤ 0 ∧ (diagonalForm lam D D = 0 ↔ D = 0) := by
  simp only [diagonalForm_eq_lorentz lam j hj hn] at hA hAD ⊢
  simpa only [lorentzCoordinates_eq_zero_iff lam j hj hn] using
    ChapterI.lemma_2_4_normal_form hA hAD

noncomputable def matrixForm (M : Matrix ι ι ℂ) (x y : ι → ℂ) : ℂ :=
  star y ⬝ᵥ M *ᵥ x

theorem matrixForm_diagonal (lam : ι → ℝ) (x y : ι → ℂ) :
    matrixForm (Matrix.diagonal (fun i => (lam i : ℂ))) x y = diagonalForm lam x y := by
  simp only [matrixForm, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, diagonalForm]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
theorem matrixForm_conjugate (M U : Matrix ι ι ℂ) (x y : ι → ℂ) :
    matrixForm (U * M * Uᴴ) x y = matrixForm M (Uᴴ *ᵥ x) (Uᴴ *ᵥ y) := by
  simp only [matrixForm, star_mulVec, conjTranspose_conjTranspose,
    Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]

noncomputable def eigenCoordinates {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x : ι → ℂ) : ι → ℂ :=
  (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ x

theorem matrixForm_eq_diagonal {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x y : ι → ℂ) :
    matrixForm M x y = diagonalForm hM.eigenvalues (eigenCoordinates hM x) (eigenCoordinates hM y) := by
  conv_lhs => rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply]
  change matrixForm ((hM.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
    (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) x y = _
  rw [matrixForm_conjugate, matrixForm_diagonal]
  rfl

theorem eigenCoordinates_eq_zero_iff {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x : ι → ℂ) :
    eigenCoordinates hM x = 0 ↔ x = 0 := by
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    (show IsUnit ((star hM.eigenvectorUnitary : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)
      from Unitary.isUnit_coe)
  constructor
  · intro hx
    apply hinj
    simpa [eigenCoordinates, Matrix.star_eq_conjTranspose] using hx
  · intro hx
    simp [hx, eigenCoordinates]

/-- Counts are over the eigenvector basis, hence include eigenvalue multiplicity. -/
noncomputable def positiveEigenvalueCount {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i => 0 < hM.eigenvalues i)).card

noncomputable def zeroEigenvalueCount {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i => hM.eigenvalues i = 0)).card

/-- Signature `(1,n-1)`: one positive eigenvalue and no zero eigenvalues.
Since all `n` eigenvalues are real, the remaining `n-1` eigenvalues are negative. -/
def HasLorentzSignature {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : Prop :=
  positiveEigenvalueCount hM = 1 ∧ zeroEigenvalueCount hM = 0

/-- The transpose convention used to represent a first-variable-linear form does not change inertia. -/
theorem signature_transpose_iff {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    HasLorentzSignature hM.transpose ↔ HasLorentzSignature hM := by
  have he := (hM.transpose.eigenvalues_eq_eigenvalues_iff hM).mpr (Matrix.charpoly_transpose M)
  simp only [HasLorentzSignature, positiveEigenvalueCount, zeroEigenvalueCount, he]

theorem signs_of_signature {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hs : HasLorentzSignature hM) :
    ∃ j, 0 < hM.eigenvalues j ∧ ∀ i, i ≠ j → hM.eigenvalues i < 0 := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hs.1
  have hzero := Finset.card_eq_zero.mp hs.2
  have hjpos : 0 < hM.eigenvalues j := by
    have hmem : j ∈ Finset.univ.filter (fun i => 0 < hM.eigenvalues i) := by rw [hj]; simp
    exact (Finset.mem_filter.mp hmem).2
  refine ⟨j, hjpos, fun i hi => ?_⟩
  have hnpos : ¬ 0 < hM.eigenvalues i := by
    intro hpos
    have hmem : i ∈ Finset.univ.filter (fun k => 0 < hM.eigenvalues k) := by simp [hpos]
    rw [hj, Finset.mem_singleton] at hmem
    exact hi hmem
  have hnzero : hM.eigenvalues i ≠ 0 := by
    intro hz
    have hmem : i ∈ Finset.univ.filter (fun k => hM.eigenvalues k = 0) := by simp [hz]
    rw [hzero] at hmem
    exact Finset.notMem_empty _ hmem
  exact lt_of_le_of_ne (le_of_not_gt hnpos) hnzero

theorem matrix_orthogonal_negative {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hs : HasLorentzSignature hM) (A D : ι → ℂ)
    (hA : 0 < (matrixForm M A A).re) (hAD : matrixForm M A D = 0) :
    (matrixForm M D D).re ≤ 0 ∧ (matrixForm M D D = 0 ↔ D = 0) := by
  obtain ⟨j, hj, hn⟩ := signs_of_signature hM hs
  simp only [matrixForm_eq_diagonal hM] at hA hAD ⊢
  simpa only [eigenCoordinates_eq_zero_iff] using
    diagonal_orthogonal_negative hM.eigenvalues j hj hn _ _ hA hAD

omit [DecidableEq ι] in
theorem matrixForm_self_im {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (D : ι → ℂ) :
    (matrixForm M D D).im = 0 := by
  have hh := congrArg Complex.im (hM.star_dotProduct_mulVec_comm D D)
  simp only [Complex.star_def, Complex.conj_im] at hh
  unfold matrixForm
  linarith

section Forms

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- ANNS's convention: linear in the first variable and conjugate-linear in the second. -/
abbrev Form (V : Type*) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ

/-- The representing matrix in the `star y dot M*x` convention.
It is the transpose of the matrix whose `(i,j)` entry is `h(b i,b j)` in ANNS. -/
noncomputable def formMatrix (b : Module.Basis ι ℂ V) (h : Form V) : Matrix ι ι ℂ :=
  fun i j => h (b j) (b i)

omit [Fintype ι] [DecidableEq ι] in
theorem formMatrix_isHermitian (b : Module.Basis ι ℂ V) (h : Form V)
    (hHerm : ∀ v w, star (h v w) = h w v) : (formMatrix b h).IsHermitian := by
  ext i j
  exact hHerm (b i) (b j)

omit [DecidableEq ι] in
theorem form_eq_matrixForm (b : Module.Basis ι ℂ V) (h : Form V) (v w : V) :
    h v w = matrixForm (formMatrix b h) (fun i => b.repr v i) (fun i => b.repr w i) := by
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    map_smulₛₗ, smul_eq_mul]
  unfold matrixForm formMatrix Matrix.mulVec dotProduct
  simp only [Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [starRingEnd_apply]
  ring

end Forms

end ANNS.HermitianSignature

namespace ANNS.ChapterI

open ANNS.HermitianSignature

/-- ANNS Lemma I.2.4 for a Hermitian representing matrix, with signature given by eigenvalue counts. -/
theorem lemma_2_4_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hs : HasLorentzSignature hM)
    (A D : ι → ℂ) (hA : 0 < matrixForm M A A) (hAD : matrixForm M A D = 0) :
    matrixForm M D D ≤ 0 ∧ (matrixForm M D D = 0 ↔ D = 0) := by
  obtain ⟨hle, heq⟩ := matrix_orthogonal_negative hM hs A D (Complex.pos_iff.mp hA).1 hAD
  exact ⟨Complex.nonpos_iff.mpr ⟨hle, matrixForm_self_im hM D⟩, heq⟩

/-- ANNS Lemma I.2.4 on a finite-dimensional vector space, in any chosen basis.
No normalized basis or normal-form equivalence is an input. -/
theorem lemma_2_4 {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] (b : Module.Basis ι ℂ V) (h : Form V)
    (hHerm : ∀ v w, star (h v w) = h w v)
    (hs : HasLorentzSignature (formMatrix_isHermitian b h hHerm))
    (A D : V) (hA : 0 < h A A) (hAD : h A D = 0) :
    h D D ≤ 0 ∧ (h D D = 0 ↔ D = 0) := by
  simp only [form_eq_matrixForm b h] at hA hAD ⊢
  obtain ⟨hle, heq⟩ := lemma_2_4_matrix (formMatrix_isHermitian b h hHerm) hs _ _ hA hAD
  refine ⟨hle, heq.trans ?_⟩
  constructor
  · intro hz
    apply b.repr.injective
    ext i
    simpa using congrFun hz i
  · intro hz
    funext i
    simp [hz]

end ANNS.ChapterI
