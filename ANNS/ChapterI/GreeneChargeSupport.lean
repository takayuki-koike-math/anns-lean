module

public import ANNS.ChapterI.GreeneHarmonicSpace

/-! # Compact support of the weak primitive improves on a complement without holes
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
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}


open scoped RealInnerProductSpace
variable {V D : Set M} {z u : Lp ℝ 2 μ}

variable {L : Functional M}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
theorem charge_bounded (hμ : IsRiemannianVolume n μ) (u : Lp ℝ 2 μ) (U : Set M) :
    Bounded n U (charge μ u) := by
  let := hμ.locallyFinite
  intro K _ hk
  refine ⟨_,mul_nonneg (norm_nonneg u)
    (norm_nonneg (ltwo μ (K.indicator (fun _ ↦ (1:ℝ))))),?_⟩
  intro f hf r hr h
  exact charge_bound u K hk.measurableSet hk.measure_lt_top.ne (hf.mem hμ)
    ((subset_tsupport f).trans hf.support) hr h

theorem solution_rep (hμ : IsRiemannianVolume n μ) (ho : IsOpen U)
    (hu : u ∈ solutions n μ U) :
    ∃ f,Harmonic n U f ∧ ∀ g,Test n U g → charge μ u g = ∫ p,f p * g p ∂μ :=
  (solutions_iff.mp hu).regularity hμ (charge_bounded hμ u U) ho

variable (n) in
def Supported (D : Set M) (L : Functional M) : Prop := ∀ f,Test n Dᶜ f → L f = 0

theorem Weak.improve (hμ : IsRiemannianVolume n μ)
    (hw : Weak n Kᶜ L) (hb : Bounded n Kᶜ L) (hk : IsCompact K) (hh : NoHoles K)
    (hd : IsCompact D) (hs : Supported n D L) : Supported n K L := by
  let := hμ.locallyFinite
  let := hμ.openPos
  obtain ⟨u,hu,he⟩ := hw.regularity hμ hb hk.isClosed.isOpen_compl
  have hz : EqOn u 0 (Kᶜ ∩ Dᶜ) := by
    apply eq_of_tests (n := n) (μ := μ) (hk.isClosed.isOpen_compl.inter hd.isClosed.isOpen_compl)
      (hu.1.continuousOn.mono inter_subset_left) (continuousOn_const (c := (0:ℝ)))
    intro g hg
    rw [← he g (hg.mono inter_subset_left),hs g (hg.mono inter_subset_right)]
    simp
  have ht : tsupport u ⊆ K ∪ D := by
    refine closure_minimal ?_ (hk.union hd).isClosed
    intro p hp
    by_contra hn
    exact hp (hz ⟨fun h ↦ hn (Or.inl h),fun h ↦ hn (Or.inr h)⟩)
  have h0 := hu.no_holes hk.isClosed hh
    ((hk.union hd).of_isClosed_subset (isClosed_tsupport _) ht)
  intro f hf
  rw [he f hf]
  have hzero : ∀ p,u p * f p = 0 := by
    intro p
    by_cases h : p ∈ K
    · simp [image_eq_zero_of_notMem_tsupport (show p ∉ tsupport f from fun e ↦ hf.support e h)]
    · simp [h0 h]
  simp [hzero]


end Beltrami

end ANNS.GreeneWu
