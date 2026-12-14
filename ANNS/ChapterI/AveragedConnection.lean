module

public import ANNS.ChapterI.TripleFrameConnection
public import ANNS.ChapterI.ManifoldCoverPartition

/-! # I.8.22. Locally finite averaging of actual frame matrices -/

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
local instance avgNorm : NormedAddCommGroup (OneForm E (Fin r → ℂ)) := inferInstance
local instance avgReal : NormedSpace ℝ (OneForm E (Fin r → ℂ)) := inferInstance
local instance avgComplex : NormedSpace ℂ (OneForm E (Fin r → ℂ)) := inferInstance

def frameTerm (j i : C.Index) (y : E) : OneForm E (Fin r → ℂ) :=
  (P i ((C.chart j).symm y) : ℂ) • C.localMatrix j i y

def averagedMatrix (j : C.Index) (y : E) : OneForm E (Fin r → ℂ) :=
  ∑ i ∈ P.finsupport ((C.chart j).symm y), C.frameTerm P j i y

include hP in
theorem frameTerm_smooth (j i : C.Index) {y : E} (hy : y ∈ (C.chart j).target) :
    ContDiffAt ℝ ∞ (C.frameTerm P j i) y := by
  by_cases hi : (C.chart j).symm y ∈ (C.chart i).source
  · have hd := contMDiffOn_iff_contDiffOn.mp
      ((P i).contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth j)))
    have hz := hd.contDiffAt ((C.chart j).open_target.mem_nhds hy)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hz).smul (C.localMatrix_smooth j i ⟨hy,hi⟩)
  · have hzero : (C.chart j).symm y ∉ tsupport (P i) := fun h ↦ hi (hP i h)
    refine (contDiffAt_const (c := (0 : OneForm E (Fin r → ℂ)))).congr_of_eventuallyEq ?_
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hzero).comp_tendsto
      ((C.chart j).continuousAt_symm hy)] with z hz
    change P i ((C.chart j).symm z) = 0 at hz
    simp only [frameTerm,hz,Complex.ofReal_zero,zero_smul]

include hP in
theorem averagedMatrix_smooth (j : C.Index) :
    ContDiffOn ℝ ∞ (C.averagedMatrix P j) (C.chart j).target := by
  intro y hy
  let s := P.fintsupport ((C.chart j).symm y)
  have h : ContDiffAt ℝ ∞ (fun z ↦ ∑ i ∈ s, C.frameTerm P j i z) y :=
    ContDiffAt.sum (fun i _ ↦ C.frameTerm_smooth P hP j i hy)
  apply ContDiffAt.contDiffWithinAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((C.chart j).continuousAt_symm hy)
    (P.eventually_finsupport_subset ((C.chart j).symm y))] with z hz
  apply Finset.sum_subset hz
  intro i _ hi
  have he : P i ((C.chart j).symm z) = 0 :=
    by_contra fun h ↦ hi ((P.mem_finsupport _).mpr h)
  simp only [frameTerm,he,Complex.ofReal_zero,zero_smul]

end ANNS.SmoothBundle.CoordinateCover
