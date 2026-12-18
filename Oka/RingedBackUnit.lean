module

public import Oka.RingedBackAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! Inverse image of the structure module and of arbitrary free modules on the site of opens. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}

theorem opens_final (f : TopCat.of X ⟶ TopCat.of Y) : (Opens.map f).Final := by
  constructor
  intro U
  let t : StructuredArrow U (Opens.map f) :=
    StructuredArrow.mk (Y := (⊤ : Opens Y)) (homOfLE (show U ≤ (Opens.map f).obj ⊤ from le_top))
  have h : IsTerminal t := IsTerminal.ofUniqueHom
    (fun _ => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)) fun _ _ =>
      StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
  exact CategoryTheory.isConnected_of_isTerminal _ h

variable (σ : Arrow R S f)

def backUnit : (back σ).obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
  let _ := opens_final f
  asIso (SheafOfModules.pullbackObjUnitToUnit.{0,0,0,0,0}
    (F := Opens.map f) (R := R) (S := S) σ)

def backFree (I : Type) :
    (back σ).obj (SheafOfModules.free I) ≅ SheafOfModules.free I :=
  let _ := opens_final f
  SheafOfModules.pullbackObjFreeIso (F := Opens.map f) (R := R) (S := S) σ I
end Oka.Grauert.Ringed
