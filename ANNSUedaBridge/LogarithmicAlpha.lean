module

public import ANNSUedaBridge.LogarithmicCycle

/-! # ANNS IV.6.10. Logarithmic lifts and exponential representatives in degree one. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

def alphaH (C : Set X) (n : ℕ) : (power C n).HOne →+ (along C).HOne :=
  (expH C).comp (includeH C n)

def toRegular (c : Cycle (power C n) T) : Cycle (convergent C) T :=
  ⟨c.total,c.val,fun i j => (c.regular i j).1,c.add⟩

theorem include_class (c : Cycle (power C n) T) :
    includeH C n c.cohomology = (toRegular c).cohomology :=
  Coeff.inclusion_class (forget_power n) c (toRegular c) (fun _ _ _ _ _ => rfl)

def exponent (c : Cycle (power C n) T) : Cycle (along C) T :=
  (toRegular c).transform (along C) (fun p : C => exponential p.val) regular_exp

theorem exponent_class (c : Cycle (power C n) T) :
    alphaH C n c.cohomology = (exponent c).cohomology := by
  rw [alphaH,AddMonoidHom.comp_apply,include_class]
  exact ((toRegular c).transformed (along C) (fun p : C => exponential p.val) regular_exp).symm

theorem power_at (c : Cycle (power C n) T) (i j : I) (p : C) (hi : p ∈ T i) (hj : p ∈ T j) :
    c.val i j p hi hj ∈ ideal C p.val ^ (n+1) :=
  (c.regular i j).2 ⟨p,hi,hj⟩

theorem exponent_flat (c : Cycle (power C n) T) : FlatAt n (exponent c) :=
  fun i j p hi hj => exponential_jet (power_at c i j p hi hj)

theorem alpha_log (g : Cycle (along C) T) (h : FlatAt n g) :
    alphaH C n (logCycle g h).cohomology = g.cohomology := by
  rw [exponent_class]
  exact Cycle.class_eq _ _ (log_value g h)

theorem log_exponent (c : Cycle (power C n) T) :
    (logCycle (exponent c) (exponent_flat c)).cohomology = c.cohomology := by
  apply Cycle.class_eq
  intro i j p hi hj
  exact injective_zero (logarithm_eval _ (based (exponent_flat c i j p hi hj))) (eval_zero (power_at c i j p hi hj))
    (log_value (exponent c) (exponent_flat c) i j p hi hj)

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
