module

public import ANNS.ChapterI.GreeneContinuousDensity

/-! # Continuity of a chart test integral in the compact-open topology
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

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}

variable {φ : Chart n → M} {ψ : Chart n → ℂ}

theorem test_integrable (ho : IsOpen U) (hk : IsCompact K) (hl : K ⊆ U) (hφ : ContinuousOn φ U) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ K) (f : C(M,ℝ)) :
    Integrable (fun y ↦ (f (φ y) : ℂ) * ψ y) volume := by
  have hc : Continuous (fun y ↦ (f (φ y) : ℂ) * ψ y) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tsupport ψ
    · exact ((Complex.continuous_ofReal.comp f.continuous).continuousAt.comp
        (hφ.continuousAt (ho.mem_nhds (hl (hs hy))))).mul hψ.continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  exact hc.integrable_of_hasCompactSupport
    (hk.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_right.trans hs))

theorem pairing_continuous [LocallyCompactSpace M] [SecondCountableTopology M]
    (ho : IsOpen U) (hk : IsCompact K) (hl : K ⊆ U) (hφ : ContinuousOn φ U)
    (hψ : Continuous ψ) (hs : tsupport ψ ⊆ K) :
    Continuous (fun f : C(M,ℝ) ↦ densityPair (fun y ↦ (f (φ y) : ℂ)) ψ) := by
  rw [continuous_iff_continuousAt]
  intro f
  have hc := hk.image_of_continuousOn (hφ.mono hl)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn f.continuous.continuousOn
  have ht := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (tendsto_id (x := 𝓝 f)) _ hc
  have hi := hψ.norm.integrable_of_hasCompactSupport (μ := volume)
    (show HasCompactSupport ψ from hk.of_isClosed_subset (isClosed_tsupport _) hs).norm
  unfold densityPair
  refine continuousAt_of_dominated
    (.of_forall fun g ↦ (test_integrable ho hk hl hφ hψ hs g).aestronglyMeasurable)
    ?_ (hi.const_mul (1+C)) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with g hg
    filter_upwards with y
    by_cases hy : y ∈ K
    · rw [norm_mul,Complex.norm_real]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h := hg (φ y) (mem_image_of_mem φ hy)
      change dist (f (φ y)) (g (φ y)) < 1 at h
      rw [dist_comm,dist_eq_norm] at h
      exact (norm_le_norm_sub_add _ (f (φ y))).trans (add_le_add h.le (hC _ (mem_image_of_mem φ hy)))
    · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hs h))]
  · filter_upwards with y
    exact (Complex.continuous_ofReal.comp (ContinuousMap.evalCLM ℝ (φ y)).continuous).continuousAt.mul
      continuousAt_const

end ANNS.GreeneWu
