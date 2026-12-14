module

public import ANNS.ChapterI.BundleCompactOperators

/-! # Smooth scalar multiplication on genuine smooth bundle sections

The existing continuous coordinate multiplier is assembled on compatible
families. The output is the pointwise product in the actual coefficient fiber.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (a : M → ℂ) (ha : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ a)

include ha in
omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem multiplier_coordinate_smooth (j : C.Index) :
    ContDiffOn ℝ ∞ (fun y ↦ a ((C.chart j).symm y)) (C.chart j).target :=
  contMDiffOn_iff_contDiffOn.mp (ha.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth j)))

def familyMultiply : C.Family →L[ℂ] C.Family :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun i ↦
    (SmoothFunctions.multiply (C.chart j).open_target (C.compact j) (C.compact_locally j)
      (fun y ↦ a ((C.chart j).symm y)) (C.multiplier_coordinate_smooth a ha j)).comp
        ((ContinuousLinearMap.proj i : (Fin r → SmoothFunctions.Space (C.chart j).open_target (C.compact j))
          →L[ℂ] SmoothFunctions.Space (C.chart j).open_target (C.compact j)).comp
            (ContinuousLinearMap.proj j : C.Family →L[ℂ]
              (Fin r → SmoothFunctions.Space (C.chart j).open_target (C.compact j))))

theorem familyMultiply_localValue (f : C.Family) (j : C.Index) {x : M}
    (hx : x ∈ (C.chart j).source) :
    C.localValue (C.familyMultiply a ha f) j x=a x • C.localValue f j x := by
  unfold localValue
  rw [← map_smul]
  congr 1
  funext i
  change a ((C.chart j).symm (C.chart j x))*(f j i).val (C.chart j x)=
    a x*(f j i).val (C.chart j x)
  rw [(C.chart j).left_inv hx]

def smoothMultiply : C.compatible →L[ℂ] C.compatible :=
  ((C.familyMultiply a ha).comp C.compatible.subtypeL).codRestrict C.compatible (by
    intro f j k x
    rw [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
      C.familyMultiply_localValue a ha f.val j x.property.1,
      C.familyMultiply_localValue a ha f.val k x.property.2,f.property j k x])

theorem smoothMultiply_glue (f : C.compatible) (x : M) :
    C.glue (C.smoothMultiply a ha f) x=a x • C.glue f x := by
  obtain ⟨j,hj⟩ := C.covers x
  rw [C.glue_eq _ j hj,C.glue_eq f j hj]
  exact C.familyMultiply_localValue a ha f.val j hj

theorem smoothMultiply_supported {K : Set M} (f : C.compatible) (hf : f ∈ C.supported K) :
    C.smoothMultiply a ha f ∈ C.supported K := by
  intro x hx
  change C.glue (C.smoothMultiply a ha f) x=0
  have hz : C.glue f x=0 := hf x hx
  rw [C.smoothMultiply_glue,hz,smul_zero]

theorem smoothMultiply_supported_scalar (f : C.compatible) :
    C.smoothMultiply a ha f ∈ C.supported (tsupport a) := by
  intro x hx
  change C.glue (C.smoothMultiply a ha f) x=0
  rw [C.smoothMultiply_glue,image_eq_zero_of_notMem_tsupport hx,zero_smul]

end ANNS.SmoothBundle.CoordinateCover
