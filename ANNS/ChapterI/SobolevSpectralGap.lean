module

public import ANNS.ChapterI.SobolevAdjointTests

/-! # ANNS I.8.34 — the exact spectral bound on the native bundle completion

The same D as in Lemma I.8.33 works. Positivity is required only on
smooth sections. The estimate at exponent zero and self-adjointness of
the realization are explicit premises.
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.EllipticEstimate

open scoped ComplexOrder

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)


theorem differential_positive_extend
    (hp : ∀ f, 0 ≤ inner ℂ (C.sobolevInclusion P 0 f) (C.sobolevInclusion P 0 (Q.map f))) :
    ∀ v : C.SobolevSpace P (0+m), 0 ≤ inner ℂ (C.sobolevToL2 P (0+m) v)
      (C.differentialSobolev P Q 0 v) := by
  intro v
  refine (C.sobolevInclusion_dense P (0+m)).induction ?_
    (isClosed_le continuous_const (by fun_prop)) v
  rintro _ ⟨f,rfl⟩
  rw [sobolevToL2_inclusion,differentialSobolev_inclusion]
  exact hp f

theorem differential_reducedSpectrum (hm : 0 < m) (he : C.SmoothEstimateAt P Q 0)
    (hs : (C.differentialRealization P Q 0).adjoint = C.differentialRealization P Q 0)
    (hp : ∀ f, 0 ≤ inner ℂ (C.sobolevInclusion P 0 f) (C.sobolevInclusion P 0 (Q.map f)))
    {D : ℝ} (hD : 0 < D)
    (hb : ∀ v : C.SobolevSpace P (0+m), C.sobolevToL2 P (0+m) v ∈
      (C.differentialRealization P Q 0).kerᗮ → ‖v‖ ≤ D * ‖C.differentialSobolev P Q 0 v‖) :
    reducedSpectrum (C.sobolevToL2 P (0+m)) (C.differentialSobolev P Q 0) ⊆
      Complex.ofReal '' Ici D⁻¹ := by
  obtain ⟨A,hA,ha⟩ := he
  have hj := C.sobolevToL2_injective P (0+m)
  have hc := C.sobolevToL2_compact P (k := 0+m) (by omega)
  have ht := C.differentialEstimate_extend P Q 0 ha
  have hr := selfAdjoint_ambient_range _ _ hj hc hA.le ht
    (C.differentialRealization_dense P Q 0) hs
  apply reducedSpectrum_lower _ _ hj hc hA.le ht hr (C.differential_positive_extend P Q hp) hD
  intro v hv
  apply (C.sobolevToL2_norm_le P (0+m) v).trans
  apply hb v
  unfold differentialRealization
  rw [realization_kernel _ _ (C.sobolevLower_injective P _)]
  exact hv

theorem differential_spectralGap (hm : 0 < m) (he : C.SmoothEstimateAt P Q 0)
    (hs : (C.differentialRealization P Q 0).adjoint = C.differentialRealization P Q 0)
    (hp : ∀ f, 0 ≤ inner ℂ (C.sobolevInclusion P 0 f) (C.sobolevInclusion P 0 (Q.map f))) :
    ∃ D : ℝ, 0 < D ∧
      (∀ v : C.SobolevSpace P (0+m), C.sobolevToL2 P (0+m) v ∈
        (C.differentialRealization P Q 0).kerᗮ → ‖v‖ ≤ D * ‖C.differentialSobolev P Q 0 v‖) ∧
      reducedSpectrum (C.sobolevToL2 P (0+m)) (C.differentialSobolev P Q 0) ⊆
        Complex.ofReal '' Ici D⁻¹ := by
  obtain ⟨D,hD,hb⟩ := C.differential_complement_estimate P Q hm he
  exact ⟨D,hD,hb,C.differential_reducedSpectrum P Q hm he hs hp hD hb⟩

end ANNS.SmoothBundle.CoordinateCover
