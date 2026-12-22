module

public import ANNS.ChapterIII.RungeLimitRestriction

/-! # ANNS III.2.179. A single sequence converging uniformly on all compact subsets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

variable {I : Type} {u : X → ℂ}

theorem compact_sequence [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (g : I → X → ℂ) (ho : IsOpen K)
    (h : ∀ L : Set X, IsCompact L → L ⊆ K → ∀ ε : ℝ,0 < ε →
      ∃ i,∀ x ∈ L,‖g i x - u x‖ < ε) :
    ∃ s : ℕ → I,∀ L : Set X,IsCompact L → L ⊆ K →
      TendstoUniformlyOn (fun n => g (s n)) u atTop L := by
  let U : Opens X := ⟨K,ho⟩
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let C := CompactExhaustion.choice ↥U
  let ε := fun n : ℕ => 1 / (n+1:ℝ)
  choose s hs using fun n => h _ ((C.isCompact n).image continuous_subtypeVal)
    (by rintro _ ⟨x,_,rfl⟩;exact x.property) (ε n) (by unfold ε;positivity)
  refine ⟨s,fun L hL hi => ?_⟩
  have hk : IsCompact ((Subtype.val : U → X) ⁻¹' L) :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hi)]
      exact hL)
  obtain ⟨m,hm⟩ := C.exists_superset_of_isCompact hk
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hδ),eventually_ge_atTop m] with n hn en
  intro x hx
  let y : U := ⟨x,hi hx⟩
  rw [dist_comm,dist_eq_norm]
  exact (hs n x ⟨y,C.subset en (hm hx),rfl⟩).trans hn

end ANNS.ChapterIII.CurveRunge
