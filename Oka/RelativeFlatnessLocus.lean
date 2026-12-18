module

public import Oka.RelativeFlatnessIdeal
public import Oka.AnalyticNonflatLocus
public import Oka.FibreDimensionSubset

/-! The obstruction ideal defines the nonfree locus with its intrinsic scheme structure on a Stein chart. -/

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

def nonfree (M : SheafOfModules.{0} X.R) := IdealFamily.zeros (obstructionIdeal M)

theorem nonfree_iff (m : Coherent X.R M) (x : X) :
    x ∈ nonfree M ↔ ¬ Module.Free (X.LocalRing x) (G X.scalars M x) := by
  let _ := StalkModule.finite X.scalars M x m.1
  exact not_congr Depth.free_iff

theorem nonfree_near (m : Coherent X.R M) (x : X) :
    x ∈ nonfree M ↔ ¬ ∃ r, LocalRank.FreeNear M x r :=
  (nonfree_iff m x).trans (not_congr (LocalRank.free_iff X.T X.scalars M x m))

theorem nonfree_analytic (m : Coherent X.R M) : AnalyticSubset X.A (nonfree M) := by
  rw [show nonfree M = {x | ¬ ∃ r, LocalRank.FreeNear M x r} from
    Set.ext fun x => nonfree_near m x]
  exact LocalRank.nonfree X.T X.scalars M X.atlas (Forster.constants X) X.coherent m

theorem fibre_obstruction (H : IsStein X.A) (m : Coherent X.R M) (f : X ⟶ Y) (x : X) :
    localDim X.A (nonfree M ∩ fibreSet f x) x = ringKrullDim
      (X.LocalRing x ⧸ (obstructionIdeal M x ⊔ (maximal Y.T (f.base x)).map (f.stalkMap x))) :=
  LocalDimension.ideal_fibre f.lift X.atlas Y.atlas (obstruction_local H m) x
end Oka.Grauert.AnalyticSpace.RelativeFlatness
