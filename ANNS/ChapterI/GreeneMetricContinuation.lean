module

public import ANNS.ChapterI.GreeneHarmonicGerm

/-! # Unique continuation and support on complements without holes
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

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


theorem Harmonic.open_support (h : Harmonic n U f) (ho : IsOpen U) :
    IsOpen (U ∩ tsupport f) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp,ht⟩
  have hx : p ∈ (chartAt (Chart n) p).source := mem_chart_source _ _
  have hw : chartAt (Chart n) p p ∈ window n p U :=
    ⟨(chartAt (Chart n) p).map_source hx,by rw [mem_preimage,(chartAt (Chart n) p).left_inv hx]; exact hp⟩
  have hv := open_window (n := n) ho p
  obtain ⟨hf,hz⟩ := (solves_iff hv inter_subset_left).mp (h.coordinates ho p)
  obtain ⟨r,hr,hs,he⟩ := ((good n p).mono inter_subset_left).propagates hv hf hz _ hw
  let B := Metric.ball (chartAt (Chart n) p p) r
  have hb : B ⊆ (chartAt (Chart n) p).target := hs.trans inter_subset_left
  have hpos : (chartAt (Chart n) p).symm '' B ∈ 𝓝 p :=
    (window_chart Metric.isOpen_ball hb).1.mem_nhds
      ⟨_,Metric.mem_ball_self hr,(chartAt (Chart n) p).left_inv hx⟩
  apply mem_of_superset hpos
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨(hs hy).2,?_⟩
  by_contra hn
  have h0 : f ∘ (chartAt (Chart n) p).symm =ᶠ[𝓝 y] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
      ((chartAt (Chart n) p).continuousAt_symm (hb hy)).tendsto
  have h1 := he y hy h0
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
  filter_upwards [hpos] with x hx'
  obtain ⟨z,hz',rfl⟩ := hx'
  exact h1 hz'

theorem Harmonic.no_holes (h : Harmonic n Kᶜ f) (hk : IsClosed K)
    (hh : NoHoles K) (hc : HasCompactSupport f) : EqOn f 0 Kᶜ := by
  have ht : closure (Kᶜ ∩ tsupport f) ⊆ tsupport f :=
    closure_minimal inter_subset_right (isClosed_tsupport _)
  have he : Kᶜ ∩ tsupport f = ∅ :=
    hh _ (h.open_support hk.isOpen_compl) inter_subset_left
      (fun p hp ↦ or_iff_not_imp_right.mpr fun hn ↦ ⟨hn,ht hp⟩)
      (hc.of_isClosed_subset isClosed_closure ht)
  intro p hp
  exact image_eq_zero_of_notMem_tsupport (fun h' ↦
    show p ∈ (∅ : Set M) by rw [← he]; exact ⟨hp,h'⟩)

theorem Harmonic.vanish [PreconnectedSpace M] [NoncompactSpace M]
    (h : Harmonic n univ f) (hc : HasCompactSupport f) : f = 0 := by
  have h' : Harmonic n (∅ : Set M)ᶜ f := by simpa using h
  exact funext fun _ ↦ h'.no_holes isClosed_empty noHoles_empty hc (by simp)


end Beltrami

end ANNS.GreeneWu
