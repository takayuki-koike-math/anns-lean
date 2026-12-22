module

public import ANNS.ChapterIII.RegularMovingProjections
public import ANNS.ChapterIII.ParameterCentre

/-! # ANNS III.2.96. An open set of uniformly finite linear projections at every point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Parametrization

theorem isolated_projection (ha : AnalyticSetAt A x) (hx : x ∈ A)
    (hd : ringKrullDim (Oka.Third.LocalRing A x) = p) :
    ∃ L : H n →L[ℂ] H p, ∀ᶠ z in 𝓝 x, z ∈ A → L z = L x → z = x := by
  obtain ⟨P,T,hP,he⟩ := formula_160 (centered_analytic ha)
    (show 0 ∈ centered A x by simpa [centered] using hx) ((centered_dimension A x).trans hd)
  let L : H n →L[ℂ] H p :=
    (ContinuousLinearMap.fst ℂ _ _).comp P.toContinuousLinearMap
  have h0 (z) (hz : z ∈ T) (he : L z = 0) : z = 0 := by
    by_contra hn
    have hv : ∀ᶠ y in 𝓝 (0 : H n), y ≠ z := continuousAt_id.eventually_ne (Ne.symm hn)
    exact (hP.small hv).self_of_nhds z ⟨hz,he⟩ rfl
  refine ⟨L,?_⟩
  rw [eventually_center x]
  filter_upwards [he] with z hz h e
  rw [map_add,add_eq_right] at e
  exact add_eq_right.mpr (h0 _ (hz.mp h) e)

theorem projections (ha : AnalyticSetAt A x) (hx : x ∈ A)
    (hd : ringKrullDim (Oka.Third.LocalRing A x) = p) :
    ∃ U ∈ 𝓝 x, ∃ k, ∃ W : Set (H n →L[ℂ] H p), IsOpen W ∧ W.Nonempty ∧
      ∀ L ∈ W, ∀ y, Few (Points L (A ∩ U) y) k := by
  obtain ⟨L,hL⟩ := isolated_projection ha hx hd
  obtain ⟨U,hU,k,hk⟩ := moving_bound ha hL
  obtain ⟨W,hW,ho,hl⟩ := _root_.mem_nhds_iff.mp hk
  exact ⟨U,hU,k,W,ho,⟨L,hl⟩,fun _ h => hW h⟩

end ANNS.ChapterIII.RegularIntegration

