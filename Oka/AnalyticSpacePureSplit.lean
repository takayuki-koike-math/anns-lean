module

public import Oka.AnalyticSpacePureSections
public import Oka.AnalyticSpaceSplitCartesian

/-! Testing a universal epimorphism on split square-zero thickenings gives a monic adjunction unit for every coherent module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {f : X ⟶ Y} (a : UniversallyEpic f)

open SplitExtension

theorem split_mono (m : Coherent Y.R M) (n : Coherent X.R N)
    (v : M ⟶ push f.lift.σ N)
    (b : ∀ U, Function.Injective (Transfer.pull (Split.map n m f v).lift.σ U)) : Mono v := by
  constructor
  intro P r s e
  ext U t
  let u := action r U.unop t
  let w := action s U.unop t
  have k : action v U.unop u = action v U.unop w :=
    congrArg (fun j => action j U.unop t) e
  have d : nil Y.T M U.unop u = nil Y.T M U.unop w :=
    b U.unop ((map_nil f.lift v u).trans
      ((congrArg (nil X.T N _) k).trans (map_nil f.lift v w).symm))
  exact congrArg (fun z : Pair Y.T M U.unop => z.snd) d

/-- The adjunction unit is injective on every coherent sheaf. -/
def PureOnCoherent (f : X ⟶ Y) : Prop :=
  ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M → Mono (Ringed.unit f.lift.σ M)

theorem UniversallyEpic.pure (a : UniversallyEpic f) : PureOnCoherent f := by
  intro M m
  exact split_mono m (Split.back_coherent m f) _
    (a.stable (Split.cartesian m f).flip).sections
end BaseChange
end Oka.Grauert.AnalyticSpace
