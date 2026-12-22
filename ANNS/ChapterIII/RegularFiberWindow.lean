module

public import ANNS.ChapterIII.RegularFiberBound

/-! # ANNS III.2.96. Uniform finite fibers near an isolated inverse image. -/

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
variable {X Y : Type} {S : Set X} {T : Set Y} {π : E → F} {D : Set E} {a : E} {b : F}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
theorem concentrated_of_compact (hs : IsCompact D) (hf : ContinuousOn π D)
    (hi : ∀ z ∈ D, π z = π a → z = a) : Concentrated π D (π a) a := by
  intro Q hQ
  obtain ⟨U,hU,ho,ha⟩ := _root_.mem_nhds_iff.mp hQ
  have hc : IsClosed (π '' (D ∩ Uᶜ)) :=
    ((hs.inter_right ho.isClosed_compl).image_of_continuousOn
      (hf.mono inter_subset_left)).isClosed
  have hn : π a ∈ (π '' (D ∩ Uᶜ))ᶜ := by
    rintro ⟨z,hz,he⟩
    exact hz.2 ((hi z hz.1 he).symm ▸ ha)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy z hz
  apply hU
  by_contra h
  exact hy ⟨z,⟨hz.1,h⟩,hz.2⟩

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem fiber_window (hd : AnalyticSetAt D a) (hf : AnalyticAt ℂ π a)
    (hi : ∀ᶠ z in 𝓝 a, z ∈ D → π z = π a → z = a) :
    ∃ U ∈ 𝓝 a, ∃ k, ∀ y : F, Few (Points π (D ∩ U) y) k := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hi.and (hf.eventually_analyticAt.and (Oka.Third.analytic_near hd)))
  have hc : IsCompact (D ∩ closedBall a r) := by
    apply (isCompact_closedBall a r).of_isClosed_subset _ inter_subset_right
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    by_cases ht : z ∈ closedBall a r
    · filter_upwards [Oka.Third.analytic_away (hs ht).2.2 (fun h => hz ⟨h,ht⟩)]
        with w hw h using hw h.1
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds ht] with w hw h using hw h.2
  have hp : Concentrated π (D ∩ closedBall a r) (π a) a := concentrated_of_compact (π := π) (a := a) hc
    (fun _ hz => (hs hz.2).2.1.continuousAt.continuousWithinAt)
    (fun _ hz => (hs hz.2).1 hz.1)
  have hg : AnalyticSetAt (D ∩ closedBall a r) a := by
    obtain ⟨m,F,hF,he⟩ := hd
    refine ⟨m,F,hF,?_⟩
    filter_upwards [he,closedBall_mem_nhds a hr] with z hz hz'
    exact (and_iff_left hz').trans hz
  obtain ⟨k,hk⟩ := fiber_bound hp hg hf
  obtain ⟨W,hW,hw⟩ := eventually_iff_exists_mem.mp hk
  refine ⟨closedBall a r ∩ π ⁻¹' W,inter_mem (closedBall_mem_nhds a hr)
    (hf.continuousAt hW),k,fun y => ?_⟩
  by_cases hy : y ∈ W
  · exact (hw y hy).mono (fun _ hz => ⟨⟨hz.1.1,hz.1.2.1⟩,hz.2⟩)
  have he : Points π (D ∩ (closedBall a r ∩ π ⁻¹' W)) y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun _ hz => hy (hz.2 ▸ (show π _ ∈ W from hz.1.2.2))
  simp [Few,he]

end ANNS.ChapterIII.RegularIntegration


