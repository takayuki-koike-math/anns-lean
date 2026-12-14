module

public import ANNS.ChapterI.PeriodicDbarConvolution

/-! # I.8.38(i)-(ii): arbitrary normalized smooth shrinking complex kernels

The periodic convolution theorems apply to any smooth compact kernels on
complex n-space with positivity, mass one and shrinking support. They are
not restricted to the particular normalized bump sequence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ContDiff

namespace ANNS.ComplexTorus

def realKernel {n : ℕ} (θ : WeakWirtinger.Space n → ℝ) : (Fin (2*n) → ℝ) → ℝ :=
  θ ∘ (coordinates n).symm

theorem realKernel_smooth {n : ℕ} {θ : WeakWirtinger.Space n → ℝ} (hc : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (realKernel θ) := hc.comp (coordinates n).symm.contDiff

theorem realKernel_compact {n : ℕ} {θ : WeakWirtinger.Space n → ℝ} (hs : HasCompactSupport θ) :
    HasCompactSupport (realKernel θ) := hs.comp_homeomorph (coordinates n).symm.toHomeomorph

theorem realKernel_integral {n : ℕ} (θ : WeakWirtinger.Space n → ℝ) :
    ∫ y,realKernel θ y=∫ x,θ x :=
  (coordinates_symm_measurePreserving n).integral_comp
    (coordinates n).symm.toHomeomorph.measurableEmbedding θ

def periodize {n : ℕ} {θ : WeakWirtinger.Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n)) :
    C(TorusL2.Torus (2*n),ℂ) :=
  TorusL2.convolutionCM (realKernel_smooth hc) (realKernel_compact hs) u

theorem periodize_lift {n : ℕ} {θ : WeakWirtinger.Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n)) :
    lift (periodize hc hs u)=PointwiseMollifiers.point volume θ (lift (u : _ → ℂ)) := by
  funext x
  change TorusL2.convolution (realKernel θ) (u : _ → ℂ) (quotient n x)=_
  rw [convolution_formula]
  simp only [realKernel,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,
    PointwiseMollifiers.point_apply]

theorem periodize_smooth {n : ℕ} {θ : WeakWirtinger.Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n)) :
    ContDiff ℝ ∞ (lift (periodize hc hs u)) := by
  rw [periodize_lift]
  exact hs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hc
    (lift_locallyIntegrable (Lp.memLp u))

theorem periodize_dbar {n : ℕ} {θ : WeakWirtinger.Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u g : TorusL2.Space (2*n))
    (j : Fin n) (hw : LocalWeakWirtinger.HasDbarOn univ (lift (u : _ → ℂ)) (lift (g : _ → ℂ)) j) :
    LocalConvolution.dbar j (lift (periodize hc hs u))=lift (periodize hc hs g) := by
  simp_rw [periodize_lift,← localConvolution_real]
  exact LocalConvolution.dbar_convolution (Complex.ofRealCLM.contDiff.comp hc)
    (hs.comp_left (map_zero Complex.ofRealCLM)) (lift_locallyIntegrable (Lp.memLp u)) j hw

theorem periodize_tendsto {n : ℕ} {ι : Type*} (θ : ι → WeakWirtinger.Space n → ℝ)
    (hc : ∀ i,ContDiff ℝ ∞ (θ i)) (hs : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i x,0 ≤ θ i x) (hm : ∀ i,∫ x,θ i x=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hb : ∀ i x,θ i x ≠ 0 → ‖x‖ ≤ r i) (u : TorusL2.Space (2*n)) :
    Tendsto (fun i ↦ ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (periodize (hc i) (hs i) u))
      l (𝓝 u) := by
  apply TorusL2.convolutionL2_tendsto (2*n) (fun i ↦ realKernel (θ i))
    (fun i ↦ realKernel_smooth (hc i)) (fun i ↦ realKernel_compact (hs i))
    (fun i y ↦ hn i ((coordinates n).symm y))
    (fun i ↦ (realKernel_integral (θ i)).trans (hm i)) l
    (fun i ↦ ‖(coordinates n).toContinuousLinearMap‖*r i)
    (by simpa using hr.const_mul ‖(coordinates n).toContinuousLinearMap‖)
  intro i y hy
  calc
    ‖y‖ = ‖coordinates n ((coordinates n).symm y)‖ := by rw [ContinuousLinearEquiv.apply_symm_apply]
    _ ≤ ‖(coordinates n).toContinuousLinearMap‖*‖(coordinates n).symm y‖ :=
      (coordinates n).toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb i _ hy) (norm_nonneg _)

theorem periodize_compact_tendsto {n : ℕ} {ι : Type*} (θ : ι → WeakWirtinger.Space n → ℝ)
    (hc : ∀ i,ContDiff ℝ ∞ (θ i)) (hs : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i x,0 ≤ θ i x) (hm : ∀ i,∫ x,θ i x=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hb : ∀ i x,θ i x ≠ 0 → ‖x‖ ≤ r i) (u : TorusL2.Space (2*n))
    {K : Set (WeakWirtinger.Space n)} (hK : IsCompact K) :
    Tendsto (fun i ↦ compactLift hK
      (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (periodize (hc i) (hs i) u)))
      l (𝓝 (compactLift hK u)) :=
  ((compactLift hK).continuous.tendsto u).comp (periodize_tendsto θ hc hs hn hm l r hr hb u)

theorem periodize_graph_tendsto {n : ℕ} {ι : Type*} (θ : ι → WeakWirtinger.Space n → ℝ)
    (hc : ∀ i,ContDiff ℝ ∞ (θ i)) (hs : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i x,0 ≤ θ i x) (hm : ∀ i,∫ x,θ i x=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hb : ∀ i x,θ i x ≠ 0 → ‖x‖ ≤ r i)
    (u : TorusL2.Space (2*n)) (g : Fin n → TorusL2.Space (2*n))
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn univ
      (lift (u : _ → ℂ)) (lift (g j : _ → ℂ)) j) :
    (∀ i j,LocalConvolution.dbar j (lift (periodize (hc i) (hs i) u))=
      lift (periodize (hc i) (hs i) (g j))) ∧
    Tendsto (fun i ↦ (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (periodize (hc i) (hs i) u),
      fun j ↦ ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (periodize (hc i) (hs i) (g j))))
      l (𝓝 (u,g)) := by
  refine ⟨fun i j ↦ periodize_dbar (hc i) (hs i) u (g j) j (hw j), ?_⟩
  exact (periodize_tendsto θ hc hs hn hm l r hr hb u).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun j ↦ periodize_tendsto θ hc hs hn hm l r hr hb (g j)))

theorem periodize_compact_ae {n : ℕ} {θ : WeakWirtinger.Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n))
    {K : Set (WeakWirtinger.Space n)} (hK : IsCompact K) :
    (compactLift hK (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (periodize hc hs u)) :
      WeakWirtinger.Space n → ℂ)=ᵐ[volume.restrict K]
        PointwiseMollifiers.point volume θ (lift (u : _ → ℂ)) := by
  rw [← periodize_lift]
  exact compactLift_continuous_ae hK (periodize hc hs u)

end ANNS.ComplexTorus
