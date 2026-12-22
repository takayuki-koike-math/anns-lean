module

public import ANNSUedaBridge.LogarithmicKernel

/-! # ANNS IV.6.10. Exponential homomorphisms to the neighborhood Picard group. -/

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
set_option maxHeartbeats 180000
set_option Elab.async false
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

open AnalyticPicard

variable [T2Space X] (hc : IsCompact C)

include hc in
def Exp : Multiplicative (convergent C).HOne →* Picard C :=
  (proposition_6_9 hc).symm.toMonoidHom.comp (AddMonoidHom.toMultiplicative (expH C))

include hc in
def alpha (n : ℕ) : Multiplicative (power C n).HOne →* Picard C :=
  (proposition_6_9 hc).symm.toMonoidHom.comp (AddMonoidHom.toMultiplicative (alphaH C n))

include hc in
theorem exp_iff (x : (convergent C).HOne) (L : Picard C) :
    Exp hc (Multiplicative.ofAdd x) = L ↔ expH C x = (AnalyticPicard.toH C L).toAdd :=
  ((proposition_6_9 hc).symm_apply_eq (x := Multiplicative.ofAdd (expH C x)) (y := L)).trans
    Multiplicative.toAdd.injective.eq_iff.symm

include hc in
theorem alpha_iff (ξ : (power C n).HOne) (L : Picard C) :
    alpha hc n (Multiplicative.ofAdd ξ) = L ↔ alphaH C n ξ = (AnalyticPicard.toH C L).toAdd :=
  ((proposition_6_9 hc).symm_apply_eq (x := Multiplicative.ofAdd (alphaH C n ξ)) (y := L)).trans
    Multiplicative.toAdd.injective.eq_iff.symm

include hc in
theorem alpha_exp (ξ : (power C n).HOne) :
    alpha hc n (Multiplicative.ofAdd ξ) = Exp hc (Multiplicative.ofAdd (includeH C n ξ)) := rfl

include hc in
theorem exists_lift (L : Picard C) :
    restrictionH C n L = 1 ↔ ∃ ξ : (power C n).HOne, alpha hc n (Multiplicative.ofAdd ξ) = L := by
  simp_rw [alpha_iff]
  exact trivial_iff L

/-- IV.6.10, μ = n+1. The full set of values over the fiber of α. -/
def values (L : Picard C) (n : ℕ) : Set (degree C n).HOne :=
  {u | ∃ ξ,alphaH C n ξ = (AnalyticPicard.toH C L).toAdd ∧ obstruction C n ξ = u}

include hc in
theorem definition_6_10 (L : Picard C) (n : ℕ) :
    values L n = obstruction C n '' {ξ | alpha hc n (Multiplicative.ofAdd ξ) = L} := by
  ext u
  exact exists_congr fun ξ => and_congr_left' (alpha_iff hc ξ L).symm

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
