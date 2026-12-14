module

public import ANNS.ChapterI.GreeneCompactRestrictions

/-! # A compactly supported order-zero harmonic functional vanishes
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


variable [PreconnectedSpace M] [NoncompactSpace M] {L : Functional M}

theorem Weak.vanish (hw : Weak n univ L) (hb : Bounded n univ L)
    (hk : IsCompact K) (hs : ∀ g,Test n Kᶜ g → L g = 0) (hf : Test n univ f) :
    L f = 0 := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,hμ⟩ := volume_exists n M
  let := hμ.locallyFinite
  let := hμ.openPos
  obtain ⟨u,hu,he⟩ := hw.regularity hμ hb isOpen_univ
  have hz : EqOn u 0 Kᶜ := by
    have hc : Continuous u := (contMDiffOn_univ.mp hu.1).continuous
    apply eq_of_tests (n := n) (μ := μ) hk.isClosed.isOpen_compl hc.continuousOn
      (continuousOn_const (c := (0 : ℝ)))
    intro g hg
    rw [← he g (hg.mono (subset_univ _)),hs g hg]
    simp
  have h : tsupport u ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro p hp
    by_contra hn
    exact hp (hz hn)
  rw [he f hf,hu.vanish (hk.of_isClosed_subset (isClosed_tsupport _) h)]
  simp

theorem annihilator (hk : IsCompact K) [CompactSpace K] (F : C(K,ℝ) →L[ℝ] ℝ)
    (h : ∀ g,Test n univ g → F (traceOn K (lap n g)) = 0) (hf : Test n univ f) :
    F (traceOn K f) = 0 := by
  let L : Functional M := F.toLinearMap.comp (traceOn K)
  have hw : Weak n univ L := h
  have hb : Bounded n univ L := by
    intro D _ _
    refine ⟨‖F‖,norm_nonneg F,fun g hg r hr hbd ↦ ?_⟩
    change |F (traceOn K g)| ≤ _
    rw [← Real.norm_eq_abs]
    exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (traceOn_norm _ hg.smooth.continuous hr hbd) (norm_nonneg F))
  apply hw.vanish hb hk _ hf
  intro g hg
  have he : traceOn K g = 0 := by
    ext p
    rw [traceOn_apply K hg.smooth.continuous]
    exact image_eq_zero_of_notMem_tsupport (fun hp ↦ hg.support hp p.property)
  change F (traceOn K g) = 0
  rw [he,map_zero]


end Beltrami

end ANNS.GreeneWu
