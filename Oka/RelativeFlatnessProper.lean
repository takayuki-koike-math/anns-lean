module

public import Oka.RelativeFlatnessSupport

/-! For a sheaf with proper support the base points above which flatness fails form an analytic subset. -/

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

def badBase (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) :=
  {y | ¬ FlatAlong f.lift M y X.scalars}

theorem bad_iff (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) :
    y ∈ badBase f M ↔ ∃ x : X, f.base x = y ∧ ¬ FlatOver f.lift M X.scalars x := by
  simp only [badBase,FlatAlong,Set.mem_ofPred_eq,not_forall,exists_prop]

theorem bad_image (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) :
    badBase f M = f.base '' nonflat f M := by
  ext y
  rw [bad_iff]
  exact exists_congr fun _ => and_comm

theorem bad_analytic (h : ProperSupport f.base M) (m : Coherent X.R M) :
    AnalyticSubset Y.A (badBase f M) := by
  rw [bad_image]
  exact remmert_on_subset f.hol X.atlas Y.atlas (analytic f m)
    (proper_subset h (analytic f m).closed (subset_support f M))

theorem along_open (h : ProperSupport f.base M) (m : Coherent X.R M) :
    IsOpen {y | FlatAlong f.lift M y X.scalars} :=
  isClosed_compl_iff.mp (bad_analytic h m).closed

theorem along_near (h : ProperSupport f.base M) (m : Coherent X.R M)
    (a : FlatAlong f.lift M y X.scalars) :
    ∀ᶠ z in 𝓝 y, FlatAlong f.lift M z X.scalars :=
  (along_open h m).mem_nhds a
end Oka.Grauert.AnalyticSpace.RelativeFlatness
