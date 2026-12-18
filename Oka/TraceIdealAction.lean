module

public import Oka.TraceIdealVanishing

/-! Test a scalar multiple of a morphism on the ambient stalks on the subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceIdeal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily CompactTrace TraceScalar
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V D : Opens X} {Z : Set X} {M N : SheafOfModules.{0} R}
variable (d : ℂ →+* Coeff R ⊤)

theorem kill (i : Z ⊆ D) (a : Coeff R D) (v : M ⟶ N)
    (h : ∀ x : Z, ∀ y : G d M x.val,
      morph d x.val v (StalkModule.act (StalkRing.germ R (i x.property) a) y) = 0) :
    actionOn M i a ≫ coefficientMap Z v = 0 := by
  apply ext_near i
  intro U j s
  change aa (coefficientMap Z v) _ (aa (actionOn M i a) _ (onSec _ _ _ s)) = 0
  have e (t : Sec M U) : aa (coefficientMap Z v) _ (onSec Z (under M) U t) =
      onSec Z (under N) U (action v U t) :=
    (onSec_natural Z ((SheafOfModules.toSheaf R).map v) U t).symm
  rw [apply_small M i a j,e]
  refine (vanishes d _).mpr ?_
  intro x hx
  rw [← morph_germ,← StalkModule.act_germ,StalkRing.restrict]
  exact h x _
end Oka.Grauert.TraceIdeal
