module

public import Oka.AnalyticSpaceAdicCoefficients
public import Oka.AnalyticSpaceBaseClosedTrace

/-! On every ordinary fibre, the cohomology of the quotient coefficients identifies with that of the pullback to a closed analytic subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily ProperBase


namespace BaseChange
variable {X Y : AnalyticSpace} (f : X ⟶ Y) (F : ClosedIdeal Y)
variable (M : SheafOfModules.{0} X.R) (q : ℕ) (z : F.space)

theorem cut_fibre_bijective :
    Function.Bijective (fibre (commutes (F.isPullback f).w) (cutMap (F.inverse f) M) z q) := by
  let i := BaseSquare.onFibre (commutes (F.isPullback f).w) z
  let w := coefficients (commutes (F.isPullback f).w) (cutMap (F.inverse f) M) z
  have t : Topology.IsClosedEmbedding i :=
    cartesian_embedding f.lift (F.map f).lift F.inclusion.lift
      (commutes (F.isPullback f).w) z (cartesian (F.isPullback f))
  have s : Function.Surjective i := (bijective (F.isPullback f) z).2
  have : IsIso w :=
    TraceOver.module_iso (F.inverse f).inclusion.lift.σ X.scalars (F.inverse f).space.scalars
      (cutMap (F.inverse f) M) (sends (commutes (F.isPullback f).w) z) t.isInducing s
      (fun p => cut_bijective (F.inverse f) M p.val)
  let _ := ClosedSupport.full t
  let _ := ClosedSupport.faithful t
  have : IsIso (AbOver.adjoint i w) := by
    change IsIso ((ClosedSupport.inverseImage i).map w ≫ (ClosedSupport.adjunction i).counit.app _)
    infer_instance
  exact AbOver.homeomorph i w t s q

def cutLinear :=
  stalkLinear F.inclusion z (derived (commutes (F.isPullback f).w)
    (cutMap (F.inverse f) M) X.scalars (F.inverse f).space.scalars q)

theorem cut_linear_bijective (h : ProperSupport f.base M) :
    Function.Bijective (cutLinear f F M q z) := by
  let a := commutes (F.isPullback f).w
  let t := cutMap (F.inverse f) M
  let l := SupportTrace.equiv f.lift.σ Y.scalars (F.inclusion.base z) _
    (TraceChange.proper_epi h (TraceIdeal.out f.lift X.scalars F.ideal M)) q
  let r := SupportTrace.equiv (F.map f).lift.σ F.space.scalars z _
    (proper_module (F.isPullback f) h) q
  have e : r ∘ cutLinear f F M q z = fibre a t z q ∘ l := by
    funext w
    exact BaseSquare.comparison a t X.scalars (F.inverse f).space.scalars Y.scalars
      F.space.scalars z (TraceChange.proper_epi h (TraceIdeal.out f.lift X.scalars F.ideal M))
        (proper_module (F.isPullback f) h) q w
  have b : Function.Bijective (r ∘ cutLinear f F M q z) :=
    e.symm ▸ (cut_fibre_bijective f F M q z).comp l.bijective
  refine ⟨fun _ _ u => b.1 (congrArg r u),fun y => ?_⟩
  obtain ⟨x,hx⟩ := b.2 (r y)
  exact ⟨x,r.injective hx⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
