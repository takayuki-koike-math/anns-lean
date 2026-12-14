module

public import ANNS.ChapterII.GraphSpectral

/-! # ANNS II.2.2: integer witnesses -/

@[expose] public section

open Matrix Finset

namespace ANNS.GraphMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
theorem isOpen_positive : IsOpen {v : ι → ℝ | Positive v} := by
  simpa [Positive,Set.ofPred_forall] using
    (isOpen_iInter_of_finite fun i : ι =>
      (isOpen_lt continuous_const (continuous_apply i) : IsOpen {v : ι → ℝ | 0 < v i}))

omit [DecidableEq ι] [Nonempty ι] in
/-- A positive common denominator, obtained by squaring a nonzero common denominator. -/
theorem clear_denominators (q : ι → ℚ) :
    ∃ D : ℤ, 0 < D ∧ ∃ z : ι → ℤ, ∀ i, (z i : ℚ) = (D : ℚ) * q i := by
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  have hs0 : (s : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  change ∀ i, ∃ z : ℤ, (z : ℚ) = (s : ℤ) • q i at hs
  choose z hz using hs
  refine ⟨(s : ℤ)^2,sq_pos_of_ne_zero hs0,fun i => (s : ℤ)*z i,?_⟩
  intro i
  simp only [Int.cast_mul,Int.cast_pow,hz,zsmul_eq_mul]
  ring

omit [DecidableEq ι] [Nonempty ι] in
/-- Strict homogeneous inequalities for a real matrix admit integer witnesses whenever
they admit real witnesses. Integrality of the matrix is unnecessary for this open condition. -/
theorem integer_witness_strict {A : Matrix ι ι ℝ}
    (h : ∃ v, Positive v ∧ Positive (A.mulVec v)) :
    ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ Positive (A.mulVec (fun i => (z i : ℝ))) := by
  let U : Set (ι → ℝ) := {v | Positive v ∧ Positive (A.mulVec v)}
  have hU : IsOpen U := isOpen_positive.inter
    (isOpen_positive.preimage (continuous_const.matrix_mulVec continuous_id))
  have hd : DenseRange (fun q : ι → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq,hAq⟩ := hd.exists_mem_open hU h
  obtain ⟨D,hD,z,hz⟩ := clear_denominators q
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hzr : (fun i => (z i : ℝ)) = (D : ℝ) • (fun i => (q i : ℝ)) := by
    funext i
    have hi := congrArg (fun r : ℚ => (r : ℝ)) (hz i)
    simpa using hi
  refine ⟨z,?_,?_⟩
  · intro i
    have hzpos : (0 : ℝ) < (z i : ℝ) := by
      rw [congr_fun hzr i]
      exact mul_pos hD' (hq i)
    exact_mod_cast hzpos
  · rw [hzr,Matrix.mulVec_smul]
    exact fun i => mul_pos hD' (hAq i)

omit [Nonempty ι] in
/-- Pairing with a positive kernel vector reads off the coordinate of a rank-one perturbation. -/
theorem rank_one_coordinate {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {v : ι → ℝ} (hv : Positive v) (he : EigenAt A 0 v)
    (j : ι) {w : ι → ℝ} {b : ℝ}
    (hw : (A + Matrix.single j j 1).mulVec w = b • Pi.single j 1) : w j = b := by
  have h := congrArg (dotProduct v) hw
  rw [Matrix.add_mulVec,Matrix.single_mulVec_eq,one_mul,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dot_eigen hA.symmetric he w] at h
  simp only [zero_mul,zero_add,dotProduct_single,mul_one,smul_eq_mul] at h
  have := hv j
  nlinarith

/-- Adding one diagonal entry makes a symmetric matrix with one-dimensional positive
kernel invertible. This is an algebraic preparation for the integer kernel witness. -/
theorem rank_one_det_ne_zero {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {v : ι → ℝ} (hv : Positive v) (he : EigenAt A 0 v) (j : ι) :
    (A + Matrix.single j j 1).det ≠ 0 := by
  let B := A + Matrix.single j j 1
  have hker : ∀ w, B.mulVec w = 0 → w = 0 := by
    intro w hw
    have hwj : w j = 0 := rank_one_coordinate hA hv he j (by simpa using hw)
    have haw : EigenAt A 0 w := by
      have h := hw
      change (A + Matrix.single j j 1).mulVec w = 0 at h
      rw [Matrix.add_mulVec,Matrix.single_mulVec_eq,one_mul,hwj] at h
      simpa [EigenAt] using h
    obtain ⟨c,hc⟩ := eigen_eq_smul_positive hA hv he haw
    have hc0 : c = 0 := by
      have h := congr_fun hc j
      simp only [Pi.smul_apply,smul_eq_mul,hwj] at h
      have := hv j
      nlinarith
    simp [hc,hc0]
  have hinj : Function.Injective B.mulVec := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub,hxy,sub_self]
  exact ((Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

/-- For an integer graph matrix with a positive real kernel vector, an adjugate column
provides a nonzero integer kernel vector; graph simplicity makes its sign constant. -/
theorem integer_witness_kernel (A : Matrix ι ι ℤ)
    (hA : GraphMatrix (A.map (Int.cast : ℤ → ℝ)))
    {v : ι → ℝ} (hv : Positive v)
    (he : EigenAt (A.map (Int.cast : ℤ → ℝ)) 0 v) :
    ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ A.mulVec z = 0 := by
  let Ar := A.map (Int.cast : ℤ → ℝ)
  let j : ι := Classical.arbitrary ι
  let B := A + Matrix.single j j 1
  let Br := B.map (Int.cast : ℤ → ℝ)
  have hBr : Br = Ar + Matrix.single j j 1 := by
    ext i k
    simp [Br,B,Ar,Matrix.single_apply]
  have hd : Br.det ≠ 0 := by rw [hBr]; exact rank_one_det_ne_zero hA hv he j
  let z : ι → ℤ := fun i => B.adjugate i j
  let zr : ι → ℝ := fun i => (z i : ℝ)
  have hadj : B.adjugate.map (Int.cast : ℤ → ℝ) = Br.adjugate :=
    (Int.castRingHom ℝ).map_adjugate B
  have hzr : zr = Br.adjugate.mulVec (Pi.single j 1) := by
    rw [Matrix.mulVec_single_one]
    ext i
    exact congrArg (fun M : Matrix ι ι ℝ => M i j) hadj
  have hprod : Br.mulVec zr = Br.det • Pi.single j 1 := by
    rw [hzr,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hzj : zr j = Br.det := rank_one_coordinate hA hv he j (by simpa [hBr] using hprod)
  have hzr0 : zr ≠ 0 := by intro h; apply hd; simpa [h] using hzj.symm
  have hazr : EigenAt Ar 0 zr := by
    nth_rw 1 [hBr] at hprod
    rw [Matrix.add_mulVec,Matrix.single_mulVec_eq,one_mul,hzj] at hprod
    simpa [EigenAt] using hprod
  obtain ⟨c,hc⟩ := eigen_eq_smul_positive hA hv he hazr
  have hc0 : c ≠ 0 := by intro h; apply hzr0; simp [hc,h]
  have hzk : A.mulVec z = 0 := by
    ext i
    apply Int.cast_injective (α := ℝ)
    have h := congr_fun hazr i
    simp only [Pi.zero_apply,Int.cast_zero]
    calc
      ((A.mulVec z i : ℤ) : ℝ) = Ar.mulVec zr i := (Int.castRingHom ℝ).map_mulVec A z i
      _ = 0 := by simpa [EigenAt] using h
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · refine ⟨-z,?_,by simp [Matrix.mulVec_neg,hzk]⟩
    intro i
    have h : (0 : ℝ) < -(zr i) := by rw [hc]; exact neg_pos.mpr (mul_neg_of_neg_of_pos hneg (hv i))
    change (0 : ℝ) < -(z i : ℝ) at h
    change 0 < -(z i)
    exact_mod_cast h
  · refine ⟨z,?_,hzk⟩
    intro i
    have h : (0 : ℝ) < zr i := by rw [hc]; exact mul_pos hpos (hv i)
    change (0 : ℝ) < (z i : ℝ) at h
    exact_mod_cast h

end ANNS.GraphMatrices

namespace ANNS.ChapterII

open ANNS.GraphMatrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- ANNS Proposition II.2.2, the full integer-vector refinement of all three clauses.
The matrix is integer-valued; its largest eigenvalue is defined after scalar extension to ℝ. -/
theorem proposition_2_2_integer (A : Matrix ι ι ℤ)
    (hA : GraphMatrix (A.map (Int.cast : ℤ → ℝ)))
    {lam : ℝ} (hlam : GreatestEigenvalue (A.map (Int.cast : ℤ → ℝ)) lam) :
    (0 < lam ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ (∀ i, 0 < A.mulVec z i)) ∧
    (lam = 0 ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ A.mulVec z = 0) ∧
    (lam < 0 ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ (∀ i, A.mulVec z i < 0)) := by
  let Ar := A.map (Int.cast : ℤ → ℝ)
  have hcast : ∀ (z : ι → ℤ) i, Ar.mulVec (fun k => (z k : ℝ)) i = (A.mulVec z i : ℝ) :=
    fun z i => ((Int.castRingHom ℝ).map_mulVec A z i).symm
  have hpos : ∀ (z : ι → ℤ), (∀ i, 0 < z i) → Positive (fun i => (z i : ℝ)) := by
    intro z hz i
    change (0 : ℝ) < (z i : ℝ)
    exact_mod_cast hz i
  have hr := proposition_2_2_real hA hlam
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    obtain ⟨z,hz,haz⟩ := integer_witness_strict (hr.1.mp h)
    refine ⟨z,hz,?_⟩
    intro i
    have hi := haz i
    rw [hcast] at hi
    exact_mod_cast hi
  · rintro ⟨z,hz,haz⟩
    apply hr.1.mpr
    refine ⟨_,hpos z hz,?_⟩
    intro i
    rw [hcast]
    exact_mod_cast haz i
  · intro h
    obtain ⟨v,hv,he⟩ := hr.2.1.mp h
    exact integer_witness_kernel A hA hv (by simpa [EigenAt] using he)
  · rintro ⟨z,hz,haz⟩
    apply hr.2.1.mpr
    refine ⟨_,hpos z hz,?_⟩
    funext i
    rw [hcast,haz]
    simp
  · intro h
    obtain ⟨z,hz,haz⟩ := integer_witness_strict (A := -Ar)
      (by simpa [Matrix.neg_mulVec] using hr.2.2.mp h)
    refine ⟨z,hz,?_⟩
    intro i
    have hi := haz i
    rw [Matrix.neg_mulVec,Pi.neg_apply,hcast] at hi
    exact_mod_cast neg_pos.mp hi
  · rintro ⟨z,hz,haz⟩
    apply hr.2.2.mpr
    refine ⟨_,hpos z hz,?_⟩
    intro i
    change 0 < -(Ar.mulVec (fun k => (z k : ℝ)) i)
    rw [hcast]
    apply neg_pos.mpr
    exact_mod_cast haz i

end ANNS.ChapterII
