module

public import Oka.ProjectiveFamilyIdeal

/-! Evaluation on the distinguished fibre maps onto the ideal of the marked set there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


abbrev along (p : Base) (M : SheafOfModules.{0} O.R) := push (sliceMap p).ringMap M

abbrev special := along b (O.vanishingIdeal D)

def evaluate : J b D ⟶ special b D where
  val := {
    app := fun U => ModuleCat.ofHom (X := (J b D).val.obj U) (Y := (special b D).val.obj U)
      { toFun := fun s =>
          ⟨pull (sliceMap b).ringMap U.unop s.val,
            show O.vanishes D _ from fun y hy =>
              ((sliceMap b).ev _ y).trans
                ((show A.vanishes (locus b D) (W := U.unop) s.val from s.property)
                  _ ⟨y.val,hy,rfl⟩)⟩
        map_add' := fun s t => Subtype.ext (map_add (pull (sliceMap b).ringMap U.unop) s.val t.val)
        map_smul' := fun a s => Subtype.ext (map_mul (pull (sliceMap b).ringMap U.unop) a s.val) }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact Subtype.ext (pull_res (sliceMap b).ringMap i.unop.le s.val).symm }

theorem epi_evaluate : Epi (evaluate b D) := by
  apply epi_of_lifts
  intro U t x hx
  let t' : Sec (O.vanishingIdeal D) (pre (slice b) U) := t
  have hv : O.vanishes D (W := pre (slice b) U) t'.val := t'.property
  obtain ⟨V,i,hxV,s,hs⟩ := extend_section (p := b) (U := U) t'.val x hx
  have hw : A.vanishes (locus b D) s := by
    rintro ⟨a,ha⟩ ⟨y,hy,rfl⟩
    have he := (sliceMap b).ev s ⟨y,ha⟩
    rw [hs,O.res,hv _ hy] at he
    exact he.symm
  exact ⟨V,i,hxV,⟨s,hw⟩,Subtype.ext hs⟩

end Oka.Grauert.ProjectiveFamily
