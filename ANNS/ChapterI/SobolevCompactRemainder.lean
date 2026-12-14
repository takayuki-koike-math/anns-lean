module

public import ANNS.ChapterI.SobolevNullCoordinates
public import ANNS.ChapterI.SobolevFredholm
public import ANNS.ChapterI.EllipticCompactRemainder

/-! # Using Rellich to absorb the penultimate Sobolev order

Tests for a null sequence can use any square partition. The normalization
argument returns exactly the bottom-order remainder in I.8.29.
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)


theorem sobolev_null_change (R : SquareSmoothPartition (E := Fin n → ℝ)
    (fun j ↦ (C.chart j).source)) (k : ℕ) {f : ℕ → C.compatible}
    (h : Tendsto (fun t ↦ C.sobolevInclusion P k (f t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ C.sobolevInclusion R k (f t)) atTop (𝓝 0) := by
  have he (s : C.compatible) : C.changeCover C s = s :=
    C.glue_injective (C.changeCover_preserves_section C s)
  obtain ⟨D,_,hb⟩ := C.sobolev_norm_change_bound C P R k
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by simpa only [he] using hb (f t))
    (by simpa using h.const_mul D)

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem smoothEstimate_of_penultimate (hm : 0 < m) (k : ℕ)
    (h : ∀ f : ℕ → C.compatible,
      Tendsto (fun t ↦ C.sobolevInclusion P (k+m-1) (f t)) atTop (𝓝 0) →
      Tendsto (fun t ↦ C.sobolevInclusion P k (Q.map (f t))) atTop (𝓝 0) →
      Tendsto (fun t ↦ C.sobolevInclusion P (k+m) (f t)) atTop (𝓝 0)) :
    C.SmoothEstimateAt P Q k := by
  have h₁ : k+m-1 < k+m := by omega
  have h₂ : k ≤ k+m-1 := by omega
  obtain ⟨D,hD,hb⟩ := EllipticEstimate.compact_remainder (C.sobolevInclusion P (k+m))
    ((C.sobolevInclusion P k).comp Q.map) (C.sobolevLower P h₁.le) (C.sobolevLower P h₂)
    (C.sobolevLower_compact P h₁) (C.sobolevLower_injective P h₂)
    (fun f hf hg ↦ h f (by simpa only [sobolevLower_inclusion] using hf) hg)
  refine ⟨D,hD,fun s ↦ ?_⟩
  simpa only [LinearMap.comp_apply,sobolevLower_inclusion] using hb s

end ANNS.SmoothBundle.CoordinateCover
