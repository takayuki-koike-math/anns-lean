module

public import ANNS.ChapterII.GraphMatrices

/-! # A proof of the spectral input in II.2 from the Rayleigh maximum principle -/

@[expose] public section

open Matrix Finset Metric
open scoped BigOperators

namespace ANNS.GraphMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem GraphMatrix.isHermitian {A : Matrix ι ι ℝ} (hA : GraphMatrix A) : A.IsHermitian := by
  ext i j
  exact hA.symmetric j i

noncomputable def selfAdjointMatrix (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).toSelfAdjoint

omit [Nonempty ι] in
theorem quadratic_eq (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    (selfAdjointMatrix A hA).val.reApplyInnerSelf x = ∑ i, ∑ j, A i j * x j * x i := by
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, PiLp.inner_apply]
  change (∑ i, x i * (A.mulVec x) i) = _
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Nonempty ι] in
theorem quadratic_abs_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hn : ∀ i j, 0 ≤ A i j) (x : EuclideanSpace ℝ ι) :
    (selfAdjointMatrix A hA).val.reApplyInnerSelf x ≤
      (selfAdjointMatrix A hA).val.reApplyInnerSelf (WithLp.toLp 2 (fun i => |x i|)) := by
  rw [quadratic_eq, quadratic_eq]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change A i j * x j * x i ≤ A i j * |x j| * |x i|
  have h : x j * x i ≤ |x j| * |x i| := by
    simpa only [abs_mul] using le_abs_self (x j * x i)
  nlinarith [mul_le_mul_of_nonneg_left h (hn i j)]

/-- The restricted Perron--Frobenius input used in ANNS II.2 is a theorem of mathlib's
Rayleigh principle plus the graph maximum principle. No external input remains. -/
theorem perronFrobenius_proved : PositivePrincipalProperty ι := by
  intro A hA hdiag
  let E := EuclideanSpace ℝ ι
  let T := (selfAdjointMatrix A hA.isHermitian).val
  have hT : IsSelfAdjoint T := (selfAdjointMatrix A hA.isHermitian).prop
  have hnonneg : ∀ i j, 0 ≤ A i j := by
    intro i j
    by_cases hij : i = j
    · subst j; exact hdiag i
    · exact hA.offdiag_nonneg i j hij
  obtain ⟨x,hx,hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num : (0 : ℝ) ≤ 1))
    T.reApplyInnerSelf_continuous.continuousOn
  have hxn : ‖x‖ = 1 := by simpa using hx
  let z : E := WithLp.toLp 2 (fun i => |x i|)
  have hzn : ‖z‖ = 1 := by
    calc
      ‖z‖ = ‖x‖ := by
        change ‖(WithLp.toLp 2 (fun i => |x i|) : EuclideanSpace ℝ ι)‖ = ‖x‖
        rw [EuclideanSpace.norm_eq x]
        simp [EuclideanSpace.norm_eq]
      _ = 1 := hxn
  have hz0 : z ≠ 0 := by intro h; simp [h] at hzn
  have hzfn0 : (fun i => z i) ≠ 0 := by
    intro h
    apply hz0
    ext i
    exact congr_fun h i
  have hzmax : IsMaxOn T.reApplyInnerSelf (sphere (0 : E) ‖z‖) z := by
    intro y hy
    have hy' : y ∈ sphere (0 : E) 1 := by simpa [hzn] using hy
    exact (hmax hy').trans (quadratic_abs_le hA.isHermitian hnonneg x)
  let lam : ℝ := ⨆ u : {u : E // u ≠ 0}, T.rayleighQuotient u
  have hez := hT.hasEigenvector_of_isMaxOn hz0 hzmax
  have he : EigenAt A lam (fun i => z i) := by
    funext i
    exact congrArg (fun w : E => w i) hez.apply_eq_smul
  have hznn : ∀ i, 0 ≤ z i := fun i => abs_nonneg (x i)
  have hzpos : Positive (fun i => z i) := by
    intro i
    by_contra h
    have hi : z i = 0 := le_antisymm (le_of_not_gt h) (hznn i)
    exact hzfn0 (eigen_nonneg_eq_zero hA he hznn ⟨i,hi⟩)
  refine ⟨lam,fun i => z i,hzpos,he,⟨_,hzfn0,he⟩,?_⟩
  intro μ u hu0 heu
  let uE : E := WithLp.toLp 2 u
  have huE0 : uE ≠ 0 := by
    intro h
    apply hu0
    exact congrArg WithLp.ofLp h
  have hTu : T uE = μ • uE := by
    ext i
    exact congr_fun heu i
  have hq : T.rayleighQuotient uE = μ := by
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      hTu, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change μ * ‖uE‖ ^ 2 / ‖uE‖ ^ 2 = μ
    exact mul_div_cancel_right₀ μ (pow_ne_zero _ (norm_ne_zero_iff.mpr huE0))
  have hb : BddAbove (Set.range (fun w : {u : E // u ≠ 0} => T.rayleighQuotient w)) := by
    refine ⟨‖T‖,?_⟩
    rintro _ ⟨w,rfl⟩
    exact (le_abs_self _).trans (T.rayleighQuotient_le_norm w)
  rw [← hq]
  exact le_ciSup hb ⟨uE,huE0⟩

end ANNS.GraphMatrices

namespace ANNS.ChapterII

open ANNS.GraphMatrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- ANNS Lemma II.2.1, with no external mathematical input. -/
theorem lemma_2_1 {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} (hlam : GreatestEigenvalue A lam)
    {u : ι → ℝ} (hu : EigenAt A lam u) (hu0 : u ≠ 0) :
    Positive u ∨ Positive (-u) :=
  lemma_2_1_of_pf perronFrobenius_proved hA hlam hu hu0

/-- ANNS Proposition II.2.2(i)--(iii), real-vector statements, without external inputs.
The integer-vector refinement is `proposition_2_2_integer` in `GraphInteger`. -/
theorem proposition_2_2_real {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} (hlam : GreatestEigenvalue A lam) :
    (0 < lam ↔ ∃ w, Positive w ∧ Positive (A.mulVec w)) ∧
    (lam = 0 ↔ ∃ w, Positive w ∧ A.mulVec w = 0) ∧
    (lam < 0 ↔ ∃ w, Positive w ∧ Positive (-(A.mulVec w))) :=
  proposition_2_2_real_of_pf perronFrobenius_proved hA hlam

/-- The existence part of ANNS II.2.5(iii), also valid without nonnegative diagonal entries. -/
theorem theorem_2_5_positive_principal {A : Matrix ι ι ℝ} (hA : GraphMatrix A) :
    ∃ lam v, Positive v ∧ EigenAt A lam v ∧ GreatestEigenvalue A lam :=
  exists_positive_principal perronFrobenius_proved hA

/-- ANNS II.2.5(iii): existence and uniqueness of the strictly positive eigenvector
normalized in the supremum norm. Algebraic simplicity of the characteristic root is a
different clause and is not claimed by this theorem. -/
theorem theorem_2_5_normalized {A : Matrix ι ι ℝ} (hA : GraphMatrix A) :
    ∃ lam, GreatestEigenvalue A lam ∧ ∃! v : ι → ℝ,
      Positive v ∧ EigenAt A lam v ∧ ‖v‖ = 1 := by
  obtain ⟨lam,v,hv,he,hgreat⟩ := theorem_2_5_positive_principal hA
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let m := (1 / v j) • v
  have hm : Positive m := fun i => mul_pos (one_div_pos.mpr (hv j)) (hv i)
  have hme : EigenAt A lam m := by
    unfold m EigenAt
    rw [Matrix.mulVec_smul, he, smul_smul, smul_smul, mul_comm]
  have hjm : m j = 1 := by simp [m,ne_of_gt (hv j)]
  have hmle : ∀ i, ‖m i‖ ≤ 1 := by
    intro i
    rw [Real.norm_eq_abs,abs_of_pos (hm i)]
    simpa [m,div_eq_mul_inv,mul_comm] using (div_le_one (hv j)).mpr (hj i (mem_univ i))
  have hmn : ‖m‖ = 1 := by
    apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hmle)
    calc
      1 = ‖m j‖ := by rw [hjm]; norm_num
      _ ≤ ‖m‖ := norm_le_pi_norm m j
  refine ⟨lam,hgreat,m,⟨hm,hme,hmn⟩,?_⟩
  rintro w ⟨hw,hwe,hwn⟩
  obtain ⟨c,hc⟩ := eigen_eq_smul_positive hA hm hme hwe
  have hcpos : 0 < c := by simpa [hc,hjm] using hw j
  have hc1 : c = 1 := by
    simpa [hc,norm_smul,Real.norm_eq_abs,abs_of_pos hcpos,hmn] using hwn
  simp [hc,hc1]

end ANNS.ChapterII
