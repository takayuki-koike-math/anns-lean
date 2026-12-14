module

public import ANNS.ChapterI.LocalConvolutionDerivatives
public import ANNS.ChapterI.ComplexTorusLocalL2

/-! # I.8.38(ii): actual periodic d-bar smoothing

Weak d-bar is specified by compact test integrals of the locally L2
periodic lifts. The classical d-bar of each smooth periodic convolution is
the convolution of the weak derivative. Both torus L2 classes then converge
simultaneously, with local L2 convergence on every compact complex set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ContDiff Convolution

namespace ANNS.ComplexTorus

theorem localConvolution_real {n : ℕ} (θ : WeakWirtinger.Space n → ℝ)
    (f : WeakWirtinger.Space n → ℂ) :
    LocalConvolution.convolution (fun x ↦ (θ x : ℂ)) f=PointwiseMollifiers.point volume θ f := by
  funext x
  rw [LocalConvolution.convolution,convolution_eq_swap]
  change (∫ y,f (x-y)*(θ y : ℂ))=∫ y,θ y • f (x-y)
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [Complex.real_smul,mul_comm]

theorem smoothSequence_localConvolution (n : ℕ) (u : TorusL2.Space (2*n)) (k : ℕ) :
    lift (TorusL2.smoothSequence (2*n) u k)=
      LocalConvolution.convolution (fun x ↦ (kernel n k x : ℂ)) (lift (u : _ → ℂ)) := by
  rw [localConvolution_real]
  funext x
  exact smoothSequence_formula n u k x

theorem smoothSequence_dbar {n : ℕ} (u g : TorusL2.Space (2*n)) (j : Fin n)
    (hw : LocalWeakWirtinger.HasDbarOn univ (lift (u : _ → ℂ)) (lift (g : _ → ℂ)) j) (k : ℕ) :
    LocalConvolution.dbar j (lift (TorusL2.smoothSequence (2*n) u k))=
      lift (TorusL2.smoothSequence (2*n) g k) := by
  rw [smoothSequence_localConvolution,smoothSequence_localConvolution]
  exact LocalConvolution.dbar_convolution
    (Complex.ofRealCLM.contDiff.comp (kernel_smooth n k))
    ((kernel_compact n k).comp_left (by simp)) (lift_locallyIntegrable (Lp.memLp u)) j hw

theorem smoothSequence_pair_tendsto (n : ℕ) (u : TorusL2.Space (2*n))
    (g : Fin n → TorusL2.Space (2*n)) :
    Tendsto (fun k ↦
      (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (TorusL2.smoothSequence (2*n) u k),
        fun j ↦ ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (TorusL2.smoothSequence (2*n) (g j) k)))
      atTop (𝓝 (u,g)) :=
  (TorusL2.smoothSequence_tendsto (2*n) u).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun j ↦ TorusL2.smoothSequence_tendsto (2*n) (g j)))

theorem smoothSequence_graph_tendsto (n : ℕ) (u : TorusL2.Space (2*n))
    (g : Fin n → TorusL2.Space (2*n))
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn univ (lift (u : _ → ℂ)) (lift (g j : _ → ℂ)) j) :
    (∀ k j,LocalConvolution.dbar j (lift (TorusL2.smoothSequence (2*n) u k))=
      lift (TorusL2.smoothSequence (2*n) (g j) k)) ∧
    Tendsto (fun k ↦
      (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (TorusL2.smoothSequence (2*n) u k),
        fun j ↦ ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (TorusL2.smoothSequence (2*n) (g j) k)))
      atTop (𝓝 (u,g)) :=
  ⟨fun k j ↦ smoothSequence_dbar u (g j) j (hw j) k,smoothSequence_pair_tendsto n u g⟩

theorem derivative_compact_ae {n : ℕ} {K : Set (WeakWirtinger.Space n)}
    (hK : IsCompact K) (u g : TorusL2.Space (2*n)) (j : Fin n)
    (hw : LocalWeakWirtinger.HasDbarOn univ (lift (u : _ → ℂ)) (lift (g : _ → ℂ)) j) (k : ℕ) :
    (compactLift hK (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ
      (TorusL2.smoothSequence (2*n) g k)) : WeakWirtinger.Space n → ℂ)=ᵐ[volume.restrict K]
      LocalConvolution.dbar j (lift (TorusL2.smoothSequence (2*n) u k)) := by
  rw [smoothSequence_dbar u g j hw k]
  exact compactLift_continuous_ae hK _

theorem smoothSequence_compact_pair_tendsto {n : ℕ} {K : Set (WeakWirtinger.Space n)}
    (hK : IsCompact K) (u : TorusL2.Space (2*n)) (g : Fin n → TorusL2.Space (2*n)) :
    Tendsto (fun k ↦
      (compactLift hK (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (TorusL2.smoothSequence (2*n) u k)),
        fun j ↦ compactLift hK (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ
          (TorusL2.smoothSequence (2*n) (g j) k))))
      atTop (𝓝 (compactLift hK u,fun j ↦ compactLift hK (g j))) :=
  (smoothSequence_compact_tendsto hK u).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun j ↦ smoothSequence_compact_tendsto hK (g j)))

end ANNS.ComplexTorus
