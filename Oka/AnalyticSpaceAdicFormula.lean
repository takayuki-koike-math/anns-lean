module

public import Oka.AnalyticSpaceAdicFibre

/-! Specialization along an arbitrary closed analytic subspace, including nilpotent thickenings, in all cohomological degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily ProperBase


namespace BaseChange
variable {X Y : AnalyticSpace} (f : X ⟶ Y) (F : ClosedIdeal Y)
variable (M : SheafOfModules.{0} X.R) (q : ℕ) (z : F.space)

theorem cut_derived :
    (image f q).map (TraceIdeal.out f.lift X.scalars F.ideal M) ≫
      derived (commutes (F.isPullback f).w) (cutMap (F.inverse f) M)
        X.scalars (F.inverse f).space.scalars q =
      derived (commutes (F.isPullback f).w) (Ringed.unit (F.inverse f).inclusion.lift.σ M)
        X.scalars (F.inverse f).space.scalars q := by
  have e := derived_natural (commutes (F.isPullback f).w)
    (Ringed.unit (F.inverse f).inclusion.lift.σ M)
    X.scalars (F.inverse f).space.scalars q
    (TraceIdeal.out f.lift X.scalars F.ideal M) (𝟙 ((pull (F.inverse f).inclusion).obj M)) (cutMap (F.inverse f) M)
    (by rw [CategoryTheory.Functor.map_id,Category.comp_id]; exact cut_triangle (F.inverse f) M)
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.comp_id] at e
  exact e

def cutEquiv (h : ProperSupport f.base M) :=
  LinearEquiv.ofBijective (cutLinear f F M q z) (cut_linear_bijective f F M q z h)

theorem cut_apply (h : ProperSupport f.base M)
    (x : G Y.scalars ((image f q).obj M) (F.inclusion.base z)) :
    cutEquiv f F M q z h (morph Y.scalars (F.inclusion.base z)
      ((image f q).map (TraceIdeal.out f.lift X.scalars F.ideal M)) x) =
    morph F.space.scalars z (change (F.isPullback f) q M) (unitLinear F.inclusion z _ x) := by
  change Ringed.stalkMap _ _ _ _ _ _ = _
  rw [← BaseSquare.after,cut_derived]
  exact (Ringed.adjoint_apply F.inclusion.lift.σ Y.scalars F.space.scalars z
      (derived (commutes (F.isPullback f).w) (Ringed.unit (F.inverse f).inclusion.lift.σ M)
        X.scalars (F.inverse f).space.scalars q) x).symm
end BaseChange
end Oka.Grauert.AnalyticSpace
