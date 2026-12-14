module

public import ANNS.ChapterI.AveragedConnection

/-! # I.8.22. Averaging preserves the inhomogeneous gauge equation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)

open ConnectionForms

variable [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (P : SmoothPartitionOfUnity C.Index 𝓘(ℝ,E) M univ)
    (hP : P.IsSubordinate (fun i ↦ (C.chart i).source))

set_option synthInstance.maxHeartbeats 250000
local instance gaugeAvgNorm : NormedAddCommGroup (OneForm E (Fin r → ℂ)) := inferInstance
local instance gaugeAvgReal : NormedSpace ℝ (OneForm E (Fin r → ℂ)) := inferInstance
local instance gaugeAvgComplex : NormedSpace ℂ (OneForm E (Fin r → ℂ)) := inferInstance

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem averagedMatrix_apply (j : C.Index) (y u : E) (v : Fin r → ℂ) :
    C.averagedMatrix P j y u v =
      ∑ i ∈ P.finsupport ((C.chart j).symm y),
        (P i ((C.chart j).symm y) : ℂ) • C.localMatrix j i y u v := by
  simp only [averagedMatrix,frameTerm,sum_apply,smul_apply]

include hP in
theorem averagedMatrix_gauge (j k : C.Index) {y : E}
    (hy : y ∈ (C.mixedTransition C j k).source) (u : E) :
    fderiv ℝ (C.frameChange C j k) y u + (C.averagedMatrix P j y u).comp (C.frameChange C j k y) =
      (C.frameChange C j k y).comp (C.averagedMatrix P k (C.mixedTransition C j k y)
        (fderiv ℝ (C.mixedTransition C j k) y u)) := by
  apply ContinuousLinearMap.ext
  intro v
  let x := (C.chart j).symm y
  let d := fderiv ℝ (C.frameChange C j k) y u v
  have hw : ∑ i ∈ P.finsupport x,(P i x : ℂ) • d = d := by
    rw [← Finset.sum_smul,← Complex.ofReal_sum,P.sum_finsupport x (mem_univ x),
      Complex.ofReal_one,one_smul]
  simp only [add_apply,ContinuousLinearMap.comp_apply,averagedMatrix_apply,
    C.mixedTransition_inverse C j k hy,map_sum,map_smul]
  rw [← show ∑ i ∈ P.finsupport x,(P i x : ℂ) • d = fderiv ℝ (C.frameChange C j k) y u v from hw]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hm : x ∈ (C.chart i).source :=
    hP i (subset_tsupport _ (show x ∈ support (P i) from (P.mem_finsupport x).mp hi))
  rw [← smul_add]
  exact congrArg (fun z ↦ (P i x : ℂ) • z) (DFunLike.congr_fun (C.localMatrix_gauge j k i hy hm u) v)

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,NormedSpace ℂ (B x)] in
theorem exists_frame_partition : ∃ Q : SmoothPartitionOfUnity C.Index 𝓘(ℝ,E) M univ,
    Q.IsSubordinate (fun i ↦ (C.chart i).source) :=
  SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ _
    (fun i ↦ (C.chart i).open_source) (fun x _ ↦ mem_iUnion.mpr (C.covers x))

end ANNS.SmoothBundle.CoordinateCover
