module

public import Oka.RelativeFlatnessTheorem
public import Oka.AnalyticSpaceBaseStructureFlat
public import Oka.AnalyticSpaceSupportPull
public import Oka.FibreDimensionSupport

/-! The nonflat locus is supported on the module and specializes to the analytic nonflat locus of a morphism. -/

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

theorem flat_off (f : X ⟶ Y) (t : x ∉ moduleSupport M) :
    FlatOver f.lift M X.scalars x := by
  let _ := Principal.off_stalk X.scalars x t
  let _ := Module.compHom (G X.scalars M x) (f.stalkMap x)
  exact (inferInstance : Module.Flat (Y.LocalRing (f.base x)) (G X.scalars M x))

theorem subset_support (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) :
    nonflat f M ⊆ moduleSupport M :=
  fun _ h => of_not_not fun t => h (flat_off f t)

theorem morphism (f : X ⟶ Y) : AnalyticSubset X.A {x | ¬BaseChange.FlatAt f x} := by
  simpa only [nonflat,← BaseChange.flat_structure] using
    analytic f (show Coherent X.R (BaseChange.functions X) from X.coherent)

theorem locally_flat (f : X ⟶ Y) : IsOpen {x | BaseChange.FlatAt f x} :=
  isClosed_compl_iff.mp (morphism f).closed
end Oka.Grauert.AnalyticSpace.RelativeFlatness
