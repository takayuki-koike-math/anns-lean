module

public import ANNS.ChapterI.EllipticSmoothLimit
public import ANNS.ChapterI.SobolevLocalL2Jets
public import ANNS.ChapterI.SobolevChoiceEquivalence

/-! # Reconstruction of smooth sections from arbitrarily high local difference bounds

The smooth representatives are obtained on a refined partition. The Hilbert-space reconstruction and change of partition identify the original Sobolev class.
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

theorem smooth_of_coordinate_differences {k : ℕ} {u : C.SobolevSpace P k}
    {s : ℕ → C.compatible}
    (hs : Tendsto (fun t ↦ C.sobolevInclusion P k (s t)) atTop (𝓝 u))
    (hc : ∀ i a,ControlledDifferences (fun t ↦ C.sobolevCoordinate P (s t) i a)) :
    ∃ g : C.compatible,C.sobolevInclusion P k g = u := by
  let v := C.sobolevToLocalL2 P k u
  have he (i : P.Index) (a : Fin r) : ∃ g : Chart n → ℂ, ContDiff ℝ ∞ g ∧
      g =ᵐ[volume] C.localL2Coordinate P i a v := by
    apply smooth_limit_of_differences (fun t ↦ C.sobolevCoordinateLM P i a (s t)) _ (hc i a)
    have ht := ((C.localL2Coordinate P i a).continuous.tendsto _).comp
      (((C.sobolevToLocalL2 P k).continuous.tendsto _).comp hs)
    simpa only [Function.comp_def,sobolevToLocalL2_inclusion,localL2Coordinate_smooth,jet] using ht
  choose f hf hf' using he
  refine ⟨C.reconstructedSmoothFamily P f hf,(C.sobolevToLocalL2_injective P k) ?_⟩
  rw [sobolevToLocalL2_inclusion]
  have h := C.reconstruct_smoothLocalData P volume (C.localL2Embedding volume P v) f hf
    (fun i a ↦ (hf' i a).symm)
  rw [C.reconstructLocalL2CLM_localize] at h
  exact h.symm

theorem smooth_of_refined_differences
    (R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {k : ℕ} {u : C.SobolevSpace P k} {s : ℕ → C.compatible}
    (hs : Tendsto (fun t ↦ C.sobolevInclusion P k (s t)) atTop (𝓝 u))
    (hc : ∀ i a,ControlledDifferences (fun t ↦ C.sobolevCoordinate R (s t) i a)) :
    ∃ g : C.compatible,C.sobolevInclusion P k g = u := by
  have hid (g : C.compatible) : C.changeCover C g = g :=
    C.glue_injective (C.changeCover_preserves_section C g)
  have ht := ((C.sobolevChange C P R k).continuous.tendsto _).comp hs
  simp only [comp_def,sobolevChange_inclusion,hid] at ht
  obtain ⟨g,hg⟩ := C.smooth_of_coordinate_differences R ht hc
  refine ⟨g,(C.sobolevChange_left_inverse C P R k).injective ?_⟩
  rw [C.sobolevChange_inclusion,hid,hg]

end ANNS.SmoothBundle.CoordinateCover
