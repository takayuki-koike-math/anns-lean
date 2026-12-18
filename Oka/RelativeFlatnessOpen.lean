module

public import Oka.RelativeFlatnessTransport

/-! Transport of the relative flatness condition along an open restriction of the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

open Locality Stein.Open

theorem open_action (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (U : Opens X) (x : U)
    (t : Y.LocalRing (f.base x.val))
    (w : G (subScalars U X.scalars) (Open.restrict U M) x) :
    StalkModule.fromOpen X.scalars M U x (act ((OpenPart.inclusion U ≫ f).stalkMap x t) w) =
      act (f.stalkMap x.val t) (StalkModule.fromOpen X.scalars M U x w) := by
  rw [StalkModule.fromOpen_act,comp_stalk]
  exact congrArg (fun a => act a (StalkModule.fromOpen X.scalars M U x w))
    (OpenPart.on_stalk U x (f.stalkMap x.val t))

theorem open_flat (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (U : Opens X) (x : U) :
    FlatOver (OpenPart.inclusion U ≫ f).lift (Open.restrict U M)
      (OpenPart.space U).scalars x ↔ FlatOver f.lift M X.scalars x.val := by
  let _ := Module.compHom (G X.scalars M x.val) (f.stalkMap x.val)
  let _ : Module (Y.LocalRing (f.base x.val))
      (G (subScalars U X.scalars) (Open.restrict U M) x) :=
    Module.compHom _ ((OpenPart.inclusion U ≫ f).stalkMap x)
  have e := LocalBase.flat_congr (R := Y.LocalRing (f.base x.val)) (S := Y.LocalRing (f.base x.val))
    (M := G (subScalars U X.scalars) (Open.restrict U M) x)
    (N := G X.scalars M x.val) (RingEquiv.refl (Y.LocalRing (f.base x.val)))
    (StalkModule.fromOpen X.scalars M U x).toAddEquiv (open_action f M U x)
  exact e

theorem open_nonflat (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (U : Opens X) :
    nonflat (OpenPart.inclusion U ≫ f) (Open.restrict U M) =
      (OpenPart.inclusion U).base ⁻¹' nonflat f M :=
  Set.ext fun x => not_congr (open_flat f M U x)
end Oka.Grauert.AnalyticSpace.RelativeFlatness
