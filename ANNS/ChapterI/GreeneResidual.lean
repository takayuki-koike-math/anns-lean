module

public import ANNS.ChapterI.GreeneOpen

/-! # One scalar direction locally suffices for generic simultaneous separation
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
open Module

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup H] [Module ℝ H] {k : ℕ} {K : Set E} {T : E → H →ₗ[ℝ] ℝ}
variable [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    {D : Set (Fin k → H)}

theorem residual_good (hk : finrank ℝ E < k) (a : Fin k → H)
    {U : Set E} (ho : IsOpen U) (ht : ∀ f,DifferentiableOn ℝ (fun x ↦ T x f) U)
    (hc : ContinuousOn (fun z : E × H ↦ T z.1 z.2) (U ×ˢ univ))
    (hh : ∀ x ∈ U,∃ h,Allowed D h ∧ T x h ≠ 0) : Good U T a D ∈ residual D := by
  have hl (x : U) : ∃ L : Set E,x.val ∈ interior L ∧ Good L T a D ∈ residual D := by
    obtain ⟨h,hd,hx⟩ := hh x.val x.property
    have hm : U ∩ {y | T y h ≠ 0} ∈ 𝓝 x.val :=
      inter_mem (ho.mem_nhds x.property)
        (((ht h).continuousOn.continuousAt (ho.mem_nhds x.property)).eventually_ne hx)
    obtain ⟨V,hV,hVo,hVx⟩ := mem_nhds_iff.mp hm
    obtain ⟨L,hcpt,hL,hLV⟩ := exists_compact_subset hVo hVx
    have he := hLV.trans hV
    obtain ⟨hs,hn⟩ := subset_inter_iff.mp he
    refine ⟨L,hL,residual_of_dense_open ?_ ?_⟩
    · exact open_good a hcpt (hc.mono (prod_mono hs Subset.rfl))
    · exact dense_good hk a (fun f ↦ (ht f).mono hs) (h := h) (fun _ hy ↦ hn hy) hd
  choose L hL hs using hl
  obtain ⟨s,hs₁,hs₂⟩ := isOpen_iUnion_countable (fun x ↦ interior (L x)) (fun _ ↦ isOpen_interior)
  refine mem_of_superset (countable_bInter_mem hs₁ |>.mpr (fun i _ ↦ hs i)) ?_
  intro p hp x hx
  have hm : x ∈ ⋃ i ∈ s,interior (L i) := by
    rw [hs₂]
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hL ⟨x,hx⟩⟩
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hm
  exact mem_iInter₂.mp hp i hi x (interior_subset hx')

end ANNS.GreeneWu
