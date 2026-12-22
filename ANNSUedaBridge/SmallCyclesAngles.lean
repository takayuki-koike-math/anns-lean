module

public import ANNSUedaBridge.SmallCyclesCremer

/-! # ANNS III.3.14–15, IV.7.4. Irrational rotations on the actual quotient ℝ/ℤ. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
abbrev Angles := AddCircle (1:ℝ)

def rot (a : Angles) : ℂ := a.toCircle

theorem rot_norm (a : Angles) : ‖rot a‖ = 1 := Circle.norm_coe _

theorem rot_real (θ : ℝ) :
    rot θ = Complex.exp ((2*Real.pi*θ:ℝ) * Complex.I) := by
  rw [rot,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one]

theorem rot_cont : Continuous rot :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

theorem rot_pow (a : Angles) (n : ℕ) : rot a ^ n = 1 ↔ n • a = 0 := by
  have hi : Injective (@AddCircle.toCircle 1) := by
    intro x y h
    apply (AddCircle.homeomorphCircle (T := 1) one_ne_zero).injective
    simpa only [AddCircle.homeomorphCircle_apply] using h
  rw [rot,← Circle.coe_pow,← AddCircle.toCircle_nsmul,Circle.coe_eq_one]
  simpa only [AddCircle.toCircle_zero] using (show (n • a).toCircle = AddCircle.toCircle (0:Angles) ↔ n • a = 0 from hi.eq_iff)

theorem aperiodic_iff (a : Angles) : Aperiodic (rot a) ↔ ¬IsOfFinAddOrder a := by
  simp only [Aperiodic,ne_eq,rot_pow,isOfFinAddOrder_iff_nsmul_eq_zero,not_exists,not_and]

theorem irrational_iff (θ : ℝ) : Aperiodic (rot θ) ↔ Irrational θ := by
  rw [aperiodic_iff,AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div,div_one]
  simp [Irrational,Set.mem_range]

end
end ANNS.ChapterIII.SmallCycles
