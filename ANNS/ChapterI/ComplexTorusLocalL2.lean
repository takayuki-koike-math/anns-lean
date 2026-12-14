module

public import ANNS.ChapterI.ComplexTorusConvolution

/-! # I.8.38(i): local L2 convergence on complex Euclidean space

Volume preservation transports torus L2 convergence to every compact set
in complex n-space. The maps are actual L2 pullbacks of representatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology

namespace ANNS.ComplexTorus

theorem coordinates_compact_measurePreserving {n : ℕ} {K : Set (WeakWirtinger.Space n)}
    (hK : IsCompact K) :
    MeasurePreserving (coordinates n) (volume.restrict K)
      (volume.restrict (coordinates n '' K)) := by
  have h := (coordinates_measurePreserving n).restrict_preimage
    (hK.image (coordinates n).continuous).measurableSet
  simpa only [preimage_image_eq _ (coordinates n).injective] using h

def compactLift {n : ℕ} {K : Set (WeakWirtinger.Space n)} (hK : IsCompact K) :
    TorusL2.Space (2*n) →L[ℝ] Lp ℂ 2 (volume.restrict K) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (coordinates n) (coordinates_compact_measurePreserving hK)).toContinuousLinearMap.comp
    (TorusL2.compactLift (hK.image (coordinates n).continuous))

theorem compactLift_coe {n : ℕ} {K : Set (WeakWirtinger.Space n)} (hK : IsCompact K)
    (u : TorusL2.Space (2*n)) :
    (compactLift hK u : WeakWirtinger.Space n → ℂ)=ᵐ[volume.restrict K] lift (u : _ → ℂ) := by
  have h₁ := Lp.coeFn_compMeasurePreserving
    (TorusL2.compactLift (hK.image (coordinates n).continuous) u)
    (coordinates_compact_measurePreserving hK)
  have h₂ := (TorusL2.compactLift_coe (hK.image (coordinates n).continuous) u).comp_tendsto
    (coordinates_compact_measurePreserving hK).quasiMeasurePreserving.tendsto_ae
  exact h₁.trans h₂

theorem lift_memLp_compact {n : ℕ} {f : TorusL2.Torus (2*n) → ℂ}
    (hf : MemLp f 2 (TorusL2.haar (2*n))) {K : Set (WeakWirtinger.Space n)} (hK : IsCompact K) :
    MemLp (lift f) 2 (volume.restrict K) :=
  (TorusL2.lift_memLp_compact hf (hK.image (coordinates n).continuous)).comp_measurePreserving
    (coordinates_compact_measurePreserving hK)

theorem lift_locallyIntegrable {n : ℕ} {f : TorusL2.Torus (2*n) → ℂ}
    (hf : MemLp f 2 (TorusL2.haar (2*n))) : LocallyIntegrable (lift f) := by
  rw [locallyIntegrable_iff]
  intro K hK
  let : IsFiniteMeasure ((volume : Measure (WeakWirtinger.Space n)).restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  exact (lift_memLp_compact hf hK).integrable (by norm_num)

theorem compactLift_continuous_ae {n : ℕ} {K : Set (WeakWirtinger.Space n)}
    (hK : IsCompact K) (f : C(TorusL2.Torus (2*n),ℂ)) :
    (compactLift hK (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ f) :
      WeakWirtinger.Space n → ℂ)=ᵐ[volume.restrict K] lift f := by
  have hq : QuasiMeasurePreserving (TorusL2.quotientMap (2*n))
      (volume.restrict (coordinates n '' K)) (TorusL2.haar (2*n)) :=
    ⟨(TorusL2.quotientMap_continuous (2*n)).aemeasurable,
      Measure.absolutelyContinuous_of_le_smul
        (TorusL2.compact_bound (hK.image (coordinates n).continuous))⟩
  have h := (f.coeFn_toLp (p := 2) (𝕜 := ℂ) (TorusL2.haar (2*n))).comp_tendsto
    (hq.comp (coordinates_compact_measurePreserving hK).quasiMeasurePreserving).tendsto_ae
  exact (compactLift_coe hK _).trans h

theorem smoothSequence_compact_tendsto {n : ℕ} {K : Set (WeakWirtinger.Space n)}
    (hK : IsCompact K) (u : TorusL2.Space (2*n)) :
    Tendsto (fun k ↦ compactLift hK
      (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (TorusL2.smoothSequence (2*n) u k)))
      atTop (𝓝 (compactLift hK u)) :=
  ((compactLift hK).continuous.tendsto u).comp (TorusL2.smoothSequence_tendsto (2*n) u)

theorem kernel_compact (n k : ℕ) : HasCompactSupport (kernel n k) :=
  (ConcreteMollifiers.compact (Fin (2*n) → ℝ) volume k).comp_homeomorph (coordinates n).toHomeomorph

end ANNS.ComplexTorus
