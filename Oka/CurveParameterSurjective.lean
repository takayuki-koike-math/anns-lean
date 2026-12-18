module

public import Oka.CurveParameterIdeal
public import Oka.RegularParameters

/-! Over a coordinate curve regularity of the parameter identifies the stalk surjectivity test for the closed ideal with comparison on the actual closed fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan StalkRing StalkModule RegularSequence IdealFamily Adic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (d : ℂ →+* Coeff R ⊤) (p : Y)

variable (m : M.IsFiniteType)
include m

theorem push_closed_iff :
    Function.Surjective (pushMap u q c.atlas.scalars p (toClosed u d {p} M)) ↔
      Function.Surjective (pushMap u q c.atlas.scalars p (Parameter.proj u M (c.parameter p))) := by
  let i := coefficientIso c u M d p m
  have w : toClosed u d {p} M ≫ i.hom = Parameter.proj u M (c.parameter p) :=
    coefficient_comm c u M d p m
  have v : Parameter.proj u M (c.parameter p) ≫ i.inv = toClosed u d {p} M := by
    rw [← w,Category.assoc,i.hom_inv_id,Category.comp_id]
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (pushMap u q c.atlas.scalars p i.inv y)
    exact ⟨x,by rw [← w,push_comp,hx,← push_comp,i.inv_hom_id,push_id]⟩
  intro h y
  obtain ⟨x,hx⟩ := h (pushMap u q c.atlas.scalars p i.hom y)
  exact ⟨x,by rw [← v,push_comp,hx,← push_comp,i.hom_inv_id,push_id]⟩

theorem closed_iff [T2Space X] (h : ∀ y, Parameter.Regular u M (c.parameter y)) :
    Function.Surjective (pushMap u q c.atlas.scalars p (toClosed u d {p} M)) ↔
      FibreComparison c u M q a p := by
  rw [push_closed_iff c u M q d p m,principal_onto u M q _ _ (h p),
    comparison_equiv c u M q a h,bijective_iff c u M q a h]
end Oka.Grauert.Curve
