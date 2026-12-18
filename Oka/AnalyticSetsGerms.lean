module

public import Oka.AnalyticSetsIntersection
public import Oka.SaturationStein
public import Oka.SharpPower

/-! Pass between ideals of section germs and submodules in the stalk of the unit sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}

variable (f : T → Coeff S U)

abbrev asSections (t : T) : Sec (SheafOfModules.unit S) U := f t

theorem unit_span (hp : p ∈ U) :
    let _ := structureAt c (SheafOfModules.unit S) p
    Submodule.map (unitEquiv c p).toLinearMap (generated f hp) =
      Uniformity.familyAt c (asSections f) hp := by
  let _ := structureAt c (SheafOfModules.unit S) p
  let v := fun j => germ S hp (f j)
  have e : (unitEquiv c p).toLinearMap ∘ v = LocalRank.germs c (asSections f) hp :=
    funext fun t => unitEquiv_germ c hp (f t)
  change Submodule.map _ (Submodule.span (stalk S p) (range v)) = _
  rw [Submodule.map_span,← range_comp,e]
  rfl

theorem mem_unit (hp : p ∈ U) (z : stalk S p) :
    z ∈ generated f hp ↔ unitEquiv c p z ∈ Uniformity.familyAt c (asSections f) hp := by
  let _ := structureAt c (SheafOfModules.unit S) p
  rw [← unit_span]
  refine ⟨fun h => ⟨z,h,rfl⟩,?_⟩
  rintro ⟨x,hx,e⟩
  exact (unitEquiv c p).injective e ▸ hx

theorem generated_eq {J : Type} (v : J → Coeff S U) (hp : p ∈ U) :
    generated f hp = generated v hp ↔ Uniformity.familyAt c (asSections f) hp =
      Uniformity.familyAt c (asSections v) hp := by
  let _ := structureAt c (SheafOfModules.unit S) p
  rw [← unit_span,← unit_span]
  exact (Submodule.map_injective_of_injective
    (f := (unitEquiv c p).toLinearMap) (unitEquiv c p).injective).eq_iff.symm
end Oka.Grauert.AnalyticSets
