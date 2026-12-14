module

public import ANNS.ChapterI.GreeneFilledCover
public import ANNS.ChapterI.GreeneEnumerate

/-! # The Greene–Wu compact cover without triangulation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}

variable {n : ℕ} [ChartedSpace (Chart n) M] [IsManifold 𝓘(ℝ,Chart n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M] [NoncompactSpace M]

/-- Greene–Wu, Lemma 10, without a triangulation hypothesis. Separate
the levels of countably many cutoffs, fill the compact pieces and remove
nested repetitions. A finite colour is enlarged away from its compact union. -/
theorem colours (hn : 2 ≤ n) :
    ∃ C : Fin (n+1) → Colour M,∀ x,∃ j i,x ∈ (C j).part i := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (Chart n) M
  obtain ⟨C⟩ := room_cover M hn
  obtain ⟨u,hu⟩ := C.regular
  obtain ⟨S,hs,ht,hc⟩ := C.families u hu
  obtain ⟨k,hk⟩ := infinite_colour S hs hc
  choose T hi ha hb he using fun i ↦ (hs i).pad (ht i) (hs k) (ht k) hk
  choose F hF using fun i ↦ (ha i).colour (hb i) (hi i) (CompactExhaustion.choice M)
  refine ⟨F,fun x ↦ ?_⟩
  obtain ⟨j,h⟩ := hc x
  obtain ⟨D,hD,hx⟩ := mem_sUnion.mp h
  obtain ⟨i,hi⟩ := hF j D (he j hD)
  exact ⟨j,i,hi.symm ▸ hx⟩

end ANNS.GreeneWu
