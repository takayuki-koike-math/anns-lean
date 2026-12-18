module

public import Oka.RelativeFlatnessRelations

/-! Equations for the annihilator of a vector modulo finitely many columns of global sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

theorem class_mem (s : J → Sec M ⊤) (z : Sec M ⊤) (x : X) (r : X.LocalRing x) :
    r ∈ sectionIdeal (action (quotientMap s) ⊤ z) x ↔
      r • atGerm z x ∈ Submodule.span (X.LocalRing x) (Set.range (fun j => atGerm (s j) x)) := by
  rw [section_mem,atGerm,← morph_germ]
  change r • linearStalk (quotientMap s) x (atGerm z x) = 0 ↔ _
  rw [← map_smul]
  exact quotient_ker s x _

theorem row_class (s : J → Sec (tuples X.R I) ⊤) (z : Sec (tuples X.R I) ⊤)
    (x : X) (r : X.LocalRing x) :
    r ∈ sectionIdeal (action (quotientMap s) ⊤ z) x ↔
      r • (fun i => StalkRing.global X.R x (z i)) ∈
        Submodule.span (X.LocalRing x) (Set.range (values X (fun j => s j) x)) := by
  let e := tupleEquiv X I x
  let P := Submodule.span (X.LocalRing x) (Set.range (fun j => atGerm (s j) x))
  have hp : P.map e.toLinearMap =
      Submodule.span (X.LocalRing x) (Set.range (values X (fun j => s j) x)) := by
    rw [Submodule.map_span,← Set.range_comp]
    apply congrArg (Submodule.span (X.LocalRing x))
    apply congrArg Set.range
    funext j
    exact coords_global x (s j)
  have hz : e (atGerm z x) = _ := coords_global x z
  rw [class_mem,← hp,← hz,← map_smul,Submodule.map_equiv_eq_comap_symm,Submodule.mem_comap]
  change _ ↔ e.symm (e _) ∈ P
  rw [LinearEquiv.symm_apply_apply]
end Oka.Grauert.AnalyticSpace.RelativeFlatness
