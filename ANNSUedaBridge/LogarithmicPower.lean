module

public import ANNSUedaBridge.GermExact
public import ANNSUedaBridge.GermExpIdeal

/-! # ANNS IV.6.10. The two quotient maps of the vanishing ideal. -/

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

/-- The (n+1)-st power of the ideal of the reduced center, on ambient germs. -/
def power (C : Set X) (n : ℕ) :=
  (convergent C).cut (fun p : C => (ideal C p.val ^ (n+1)).toAddSubgroup)

theorem power_iff : (power C n).pred a ↔
    (convergent C).pred a ∧ ∀ p : U, a p ∈ ideal C p.val.val ^ (n+1) := Iff.rfl

theorem forget_power (n : ℕ) (h : (power C n).pred a) : (convergent C).pred a := h.1

theorem forget_next (n : ℕ) (h : (power C (n+1)).pred a) : (power C n).pred a :=
  power_iff.mpr ⟨h.1,fun p => Ideal.pow_le_pow_right (Nat.le_succ _) (h.2 p)⟩

def projection (n : ℕ) (p : C) : Stalk p.val →+ R p n :=
  (FormalCoefficient.quotient p n).toAddMonoidHom

theorem projects (n : ℕ) (h : (convergent C).pred a) :
    (jets C n).pred (U := U) (fun p => projection n p.val (a p)) :=
  regular_jet (a := a) h n

theorem leads (n : ℕ) (h : (power C n).pred a) :
    (degree C n).pred (U := U) (fun p => projection (n+1) p.val (a p)) :=
  ⟨projects _ h.1,fun p => Ideal.Quotient.eq_zero_iff_mem.mpr (h.2 p)⟩

def includeH (C : Set X) (n : ℕ) : (power C n).HOne →+ (convergent C).HOne :=
  Coeff.inclusion (R := power C n) (P := convergent C) (forget_power n)

def down (C : Set X) (n : ℕ) : (power C (n+1)).HOne →+ (power C n).HOne :=
  Coeff.inclusion (R := power C (n+1)) (P := power C n) (forget_next n)

def restriction (C : Set X) (n : ℕ) : (convergent C).HOne →+ (jets C n).HOne :=
  (convergent C).induce (jets C n) (projection n) (projects n)

/-- The class u_{n+1}(I,L,ξ) for the chosen logarithmic lift ξ. -/
def obstruction (C : Set X) (n : ℕ) : (power C n).HOne →+ (degree C n).HOne :=
  (power C n).induce (degree C n) (projection (n+1)) (leads n)

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
