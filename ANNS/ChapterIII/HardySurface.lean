module

public import ANNS.ChapterIII.HardyMoments

/-! # ANNS III.1, formulas (113), (115) and (116). Euclidean surface area and the factorial factors -/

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

/-- The squared norm on a fixed slice. The radius-r surface measure is expressed in
unit sphere coordinates with the factor r^(2m-1). -/
def energy (r : ℝ) (f : W ι → ℂ) :=
  r ^ (2 * Fintype.card ι - 1) * ∫ z : S ι, ‖f (r • z.val)‖ ^ 2 ∂area ι

def sphereArea (ι : Type) [Fintype ι] (r : ℝ) :=
  r ^ (2 * Fintype.card ι - 1) * (area ι).real univ

theorem energy_rotate (r : ℝ) (f : W ι → ℂ) (L : UnitaryMap ι) :
    energy r (f ∘ L) = energy r f := by
  unfold energy
  rw [← integral_rotate L (fun z ↦ ‖f (r • z.val)‖ ^ 2)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg (fun x ↦ ‖f x‖ ^ 2) (map_smul (asReal L) r z.val)

theorem mono_real_smul (a : ι → ℕ) (r : ℝ) (v : W ι) :
    mono a (r • v) = (r : ℂ) ^ (∑ i, a i) * mono a v := by
  rw [← mono_smul,Complex.coe_smul]

theorem mono_energy {k : ℕ} {a : ι → ℕ} (ha : a ∈ indices ι k) (r : ℝ) :
    energy r (mono a) = r ^ (2*k + 2*Fintype.card ι - 1) * moment a := by
  have hm : 0 < Fintype.card ι ∨ k = 0 := by
    by_cases h : Nonempty ι
    · exact .inl Fintype.card_pos
    · let _ := not_nonempty_iff.mp h
      exact .inr (by simpa using (mem_indices.mp ha).symm)
  unfold energy moment
  simp_rw [mono_real_smul,mem_indices.mp ha,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,mul_pow]
  rw [integral_const_mul,← mul_assoc]
  congr 1
  rw [← pow_mul, Nat.mul_comm k,pow_mul,sq_abs,← pow_mul,← pow_add]
  congr 1
  omega

variable [Nonempty ι]

theorem sphereArea_eq (ι : Type) [Fintype ι] [Nonempty ι] (r : ℝ) :
    sphereArea ι r = 2 * Real.pi ^ Fintype.card ι /
      (Fintype.card ι - 1).factorial * r ^ (2*Fintype.card ι - 1) := by
  rw [sphereArea,area_univ,mul_comm]

theorem area_pos (ι : Type) [Fintype ι] [Nonempty ι] : 0 < (area ι).real univ := by
  rw [area_univ]
  positivity

theorem moment_pos (a : ι → ℕ) : 0 < moment a := by
  have h := moment_card (mem_indices.mpr (rfl : ∑ i, a i = _))
  by_contra! hn
  have hn' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (multi a)) hn
  apply (area_pos ι).not_ge
  rw [← h]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn'

theorem moment_factorial {k : ℕ} {a : ι → ℕ} (ha : a ∈ indices ι k) :
    moment a = 2 * Real.pi ^ Fintype.card ι * (∏ i, (a i).factorial : ℕ) /
      (k + Fintype.card ι - 1).factorial := by
  have hm := Fintype.card_pos (α := ι)
  have e := moment_card ha
  rw [card_indices,area_univ,add_comm (Fintype.card ι) k] at e
  have hf : ((k + Fintype.card ι - 1).factorial : ℝ) =
      ((k + Fintype.card ι - 1).choose k : ℝ) *
        ((∏ i, (a i).factorial : ℕ) * (multi a : ℝ)) * (Fintype.card ι - 1).factorial := by
    norm_cast
    rw [multi,Nat.multinomial_spec,mem_indices.mp ha]
    convert (Nat.choose_mul_factorial_mul_factorial (show k ≤ k + Fintype.card ι - 1 by omega)).symm using 2
    congr 1
    omega
  apply (eq_div_iff (by positivity : ((k + Fintype.card ι - 1).factorial : ℝ) ≠ 0)).mpr
  rw [hf]
  rw [eq_div_iff (by positivity : ((Fintype.card ι - 1).factorial : ℝ) ≠ 0)] at e
  linear_combination ((∏ i, (a i).factorial : ℕ) : ℝ) * e

theorem formula_115 (a : ι → ℕ) (r : ℝ) :
    energy r (mono a) = 2 * Real.pi ^ Fintype.card ι * (∏ i, (a i).factorial : ℕ) /
      ((∑ i, a i) + Fintype.card ι - 1).factorial * r ^ (2*(∑ i, a i) + 2*Fintype.card ι - 1) := by
  have ha := mem_indices.mpr (rfl : ∑ i, a i = _)
  rw [mono_energy ha,moment_factorial ha,mul_comm]

end ANNS.ChapterIII.Hardy
