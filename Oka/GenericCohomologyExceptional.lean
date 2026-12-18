module

public import Oka.RelativeFlatnessResidual
public import Oka.AnalyticSpaceBaseFlat
public import Oka.AnalyticSpaceCohomologySpecialization
public import Oka.FlatFamilySimultaneous

/-! A common analytic exceptional set for fibrewise flatness and local freeness in all degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}

def exceptional (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) :=
  badBase f M ∪ ImageRank.singular f.lift M

theorem outside (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) :
    y ∉ exceptional f M ↔ FlatAlong f.lift M y X.scalars ∧
      ∀ q, ∃ r, LocalRank.FreeNear ((image f q).obj M) y r := by
  rw [exceptional,Set.mem_union,not_or,ImageRank.outside]
  exact and_congr not_not Iff.rfl

theorem analytic (h : ProperSupport f.base M) (m : Coherent X.R M) :
    AnalyticSubset Y.A (exceptional f M) :=
  AnalyticSets.union (bad_analytic h m)
    (ImageRank.singular_analytic f.lift M Y.scalars X.atlas Y.atlas h m
      (RingHom.ext (reduce_constant Y)) Y.coherent)

theorem meagre (h : ProperSupport f.base M) (m : Coherent X.R M)
    (b : ∀ y : Y, IsReduced (Y.LocalRing y)) : IsMeagre (exceptional f M) := by
  apply (bad_meagre f m b).union
  refine IsMeagre.mono ?_ (isMeagre_iUnion fun q => nonfree_meagre (on_support f h m q) b)
  intro y l
  by_contra e
  refine (ImageRank.outside f.lift M y).mpr ?_ l
  intro q
  by_contra k
  exact e (mem_iUnion.mpr ⟨q,(nonfree_near (on_support f h m q) y).mpr k⟩)

theorem dense (h : ProperSupport f.base M) (m : Coherent X.R M)
    (b : ∀ y : Y, IsReduced (Y.LocalRing y)) : Dense (exceptional f M)ᶜ :=
  dense_of_mem_residual (meagre h m b)
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
