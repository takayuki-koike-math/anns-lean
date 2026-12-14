module

public import ANNS.ChapterI.GreeneGlobalBarrier

/-! # Compact support estimate for the Laplace–Beltrami operator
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


omit [T2Space M] [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
theorem Test.mem (hμ : IsRiemannianVolume n μ) (hf : Test n U f) : MemLp f 2 μ := by
  let := hμ.locallyFinite
  exact hf.smooth.continuous.memLp_of_hasCompactSupport hf.compact

omit [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M] [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
    [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
theorem Test.square (hf : Test n U f) : Test n U (fun p ↦ f p ^ 2) := by
  simp only [sq]
  exact hf.mul_right hf.smooth

variable [PreconnectedSpace M] [NoncompactSpace M]

theorem lap_estimate (hμ : IsRiemannianVolume n μ) (hk : IsCompact K) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ f,Test n K f → ‖ltwo μ f‖ ≤ C * ‖ltwo μ (lap n f)‖ := by
  let := hμ.locallyFinite
  obtain ⟨w,hw,hp,hd⟩ := barrier n hk
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn hw.smooth.continuous.continuousOn
  refine ⟨2 * |r|,by positivity,?_⟩
  intro f hf
  have hf' := hf.mono (subset_univ K)
  have hs := hf'.square
  have hwf := (hf.mul_left hw.smooth).mem hμ
  have he := (hs.mul_left hw.laplacian.smooth).smooth
  have ht := (hs.laplacian.mul_left hw.smooth).smooth
  refine barrier_bound (w := w) (d := lap n w) (e := lap n (fun p ↦ f p ^ 2))
    (abs_nonneg _) (hf.mem hμ) (hf.laplacian.mem hμ) hwf ?_
    (fun p hy ↦ hd p (hf.support (subset_tsupport _ hy))) ?_
    (he.continuous.integrable_of_hasCompactSupport hs.compact.mul_left)
    (ht.continuous.integrable_of_hasCompactSupport hw.compact.mul_right)
    (swap hμ hw hs)
  · intro p hy
    rw [← Real.norm_eq_abs]
    exact (hr p (hf.support (subset_tsupport _ hy))).trans (le_abs_self _)
  · intro p
    rw [lap_square hf.smooth,energy_inner]
    linarith [mul_nonneg (hp p) (real_inner_self_nonneg (x := gradient n f p))]


end Beltrami

end ANNS.GreeneWu
