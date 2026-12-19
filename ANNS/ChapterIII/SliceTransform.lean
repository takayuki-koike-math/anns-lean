module

public import ANNS.ChapterII.CauchyOperator
public import ANNS.ChapterIII.CurrentDolbeault
public import ANNS.ChapterIII.TestInclusion
public import ANNS.ChapterI.VectorTestFunctionTopology

/-! # ANNS III.2.114. Cauchy transformation along any coordinate, smoothly in all parameters -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

def line (i : Fin n) (f : H n → ℂ) (z : H n) (w : ℂ) : ℂ := f (z + w • e i)

def solveOne (i : Fin n) (f : H n → ℂ) (z : H n) : ℂ :=
  (Real.pi:ℂ)⁻¹ * transform (line i f z) 0

theorem line_joint (i : Fin n) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ ↿(line i f) :=
  hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))

theorem line_smooth (i : Fin n) (hf : ContDiff ℝ ∞ f) (z : H n) :
    ContDiff ℝ ∞ (line i f z) :=
  hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem line_support (i : Fin n) (hf : HasCompactSupport f) (z : H n) :
    ∃ K : Set ℂ, IsCompact K ∧
      ∀ y w,y ∈ ball z 1 → w ∉ K → line i f y w = 0 := by
  let F := fun u : H n × H n ↦ u.1 i - u.2 i
  refine ⟨F '' (tsupport f ×ˢ closedBall z 1),(hf.prod (isCompact_closedBall _ _)).image
    (by unfold F;fun_prop),fun y w hy hw ↦ ?_⟩
  unfold line
  apply image_eq_zero_of_notMem_tsupport
  intro h
  apply hw
  refine ⟨(y+w • e i,y),⟨h,ball_subset_closedBall hy⟩,?_⟩
  simp [F, e]

theorem line_compact (i : Fin n) (hf : HasCompactSupport f) (z : H n) :
    HasCompactSupport (line i f z) := by
  obtain ⟨K,hK,he⟩ := line_support i hf z
  exact exists_compact_iff_hasCompactSupport.mp ⟨K,hK,fun w ↦ he z w (mem_ball_self one_pos)⟩

theorem solveOne_smooth (i : Fin n) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ContDiff ℝ ∞ (solveOne i f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨K,hK,he⟩ := line_support i hk z
  unfold solveOne
  refine contDiffAt_const.mul ?_
  exact (contDiffOn_convolution_right_with_param_comp (n := ⊤) (g := line i f)
    (v := fun _ ↦ 0) (ContinuousLinearMap.mul ℝ ℂ) contDiffOn_const isOpen_ball hK he
    kernel_L1 (line_joint i hf).contDiffOn).contDiffAt (ball_mem_nhds z one_pos)

end ANNS.ChapterIII.LocalDolbeault
