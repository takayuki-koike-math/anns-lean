module

public import ANNS.ChapterIII.HardyLinearMoment
public import ANNS.ChapterIII.HardyIndices
public import ANNS.ChapterIII.HardyPolynomialNorm

/-! # ANNS III.1, formula (115). Recovering the moments by unitary invariance -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

theorem mono_norm (a : ι → ℕ) (v : W ι) :
    ‖mono a v‖ ^ 2 = ∏ i, (‖v i‖ ^ 2) ^ a i := by
  rw [mono,norm_prod,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [norm_pow,← pow_mul,← pow_mul,Nat.mul_comm]

theorem inner_pow (v z : W ι) (k : ℕ) :
    inner ℂ v z ^ k = ∑ a ∈ indices ι k, (multi a * conj (mono a v)) * mono a z := by
  rw [PiLp.inner_apply,multinomial]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [RCLike.inner_apply,mono,mul_pow,Finset.prod_mul_distrib,map_prod,map_pow]
  ring

theorem linearMoment_sum (v : W ι) (k : ℕ) :
    linearMoment v k = ∑ a ∈ indices ι k, ((multi a : ℝ)^2 * moment a) *
      ∏ i, (‖v i‖ ^ 2) ^ a i := by
  unfold linearMoment
  simp_rw [inner_pow]
  rw [orthogonal_expansion (indices ι k) (fun a ↦ multi a * conj (mono a v))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [norm_mul,Complex.norm_natCast,RCLike.norm_conj,mul_pow,mono_norm]
  ring

theorem moment_relation [Nonempty ι] (u : S ι) {k : ℕ} {a : ι → ℕ}
    (ha : a ∈ indices ι k) : (multi a : ℝ) * moment a = linearMoment u.val k := by
  have h (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
      ∑ b ∈ indices ι k, ((multi b : ℝ)^2 * moment b) * ∏ i, x i ^ b i =
        ∑ b ∈ indices ι k, ((multi b : ℝ) * linearMoment u.val k) * ∏ i, x i ^ b i := by
    let v : W ι := WithLp.toLp 2 fun i ↦ (Real.sqrt (x i) : ℂ)
    have hv (i : ι) : ‖v i‖ ^ 2 = x i := by
      change ‖(Real.sqrt (x i) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hx i)]
    have e := (linearMoment_sum v k).symm.trans (linearMoment_eq u v k)
    rw [EuclideanSpace.norm_sq_eq,multinomial,Finset.sum_mul] at e
    simp_rw [hv] at e
    refine e.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
    ring
  have e := recover_coefficients (indices ι k) (fun b ↦ (multi b : ℝ)^2 * moment b)
    (fun b ↦ (multi b : ℝ) * linearMoment u.val k) h ha
  apply mul_left_cancel₀ (show (multi a : ℝ) ≠ 0 by exact_mod_cast (multi_pos a).ne')
  rw [← mul_assoc,← sq]
  exact e

/-- Summing the multinomial expansion of 1 on the sphere fixes the normalization. -/
theorem sum_moments (ι : Type) [Fintype ι] (k : ℕ) :
    ∑ a ∈ indices ι k, (multi a : ℝ) * moment a = (area ι).real univ := by
  simp_rw [moment,← integral_const_mul]
  rw [← integral_finsetSum (indices ι k) (fun a _ ↦ (mono_int a).const_mul (multi a : ℝ))]
  have he (z : S ι) : ∑ a ∈ indices ι k, (multi a : ℝ) * ‖mono a z‖ ^ 2 = 1 := by
    simp_rw [mono_norm]
    rw [← multinomial,← EuclideanSpace.norm_sq_eq,sphere_norm,one_pow,one_pow]
  simp_rw [he]
  simp

theorem moment_card [Nonempty ι] {k : ℕ} {a : ι → ℕ} (ha : a ∈ indices ι k) :
    (indices ι k).card * ((multi a : ℝ) * moment a) = (area ι).real univ := by
  let i : ι := Classical.arbitrary _
  let u : S ι := ⟨EuclideanSpace.single i 1, by simp⟩
  rw [← sum_moments ι k,moment_relation u ha,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ hb ↦ (moment_relation u hb).symm

end ANNS.ChapterIII.Hardy
