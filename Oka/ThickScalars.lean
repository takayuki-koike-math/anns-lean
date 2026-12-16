module

public import Oka.CoherentMaps

/-! Restriction of scalars along a reduction. The reduced structure sheaf is a quotient of the ambient structure sheaf as a module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Layers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
open Stein Stein.Thickening SiteSections
variable {B : Functions Y} (D : Thickening R B)


abbrev π : R ⟶ ((Opens.map (𝟙 (TopCat.of Y))).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Y)).obj B.R := D.π

abbrev forget := direct (π D)

theorem finite_id : FiniteOver (𝟙 (TopCat.of Y)) where
  finite y := Set.Subsingleton.finite (fun _ hx _ hz =>
    (show _ = y from hx).trans (show _ = y from hz).symm)
  closed p U h := ⟨U,h ⟨p,rfl⟩,le_rfl⟩

abbrev algebra := (forget D).obj (SheafOfModules.unit B.R)

def unitMap : SheafOfModules.unit R ⟶ algebra D where
  val := {
    app := fun V => ModuleCat.ofHom
      (X := Sec (SheafOfModules.unit R) V.unop) (Y := Sec (algebra D) V.unop)
      { toFun := D.map V.unop
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun a x => map_mul (D.map V.unop) a x }
    naturality := by
      intro V W i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact D.map_res i.unop.le x }

theorem epi_unit : Epi (unitMap D) := by
  apply epi_of_lifts
  intro U s p hp
  exact D.onto (U := U) s p hp


end Oka.Grauert.Layers
