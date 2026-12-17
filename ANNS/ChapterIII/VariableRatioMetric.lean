module

public import ANNS.ChapterIII.PlaneAndDiskFormula
public import ANNS.ChapterIII.ProjectiveMass

/-! # ANNS III.2.24. A smooth tangent metric for which proportionality is not constant -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open FubiniStudy
open scoped TensorProduct ComplexConjugate ComplexOrder

variable {A : Atlas X} (h : A.Pure 1)

namespace VariableRatio

abbrev frame := curveDisplay line_pure 0

theorem frame_mem (z : ℂ) : z ∈ frame.base :=
  (curve_base _ _ _).mpr (mem_univ _)

def data : Metric.NormData (bundle line_pure).data Unit where
  chart _ := frame
  value _ x := Real.exp (-radial 1 (lineHomeo x))
  cover x := ⟨(),frame_mem x⟩
  pos _ _ _ := Real.exp_pos _
  smooth _ := by
    have hd : ContDiff ℝ ∞ (fun z : H 1 ↦ Real.exp (-radial 1 z)) := (radial_smooth 1).neg.exp
    refine hd.contDiffOn.congr ?_
    intro w _
    exact congrArg (fun z ↦ Real.exp (-radial 1 z)) (lineHomeo.apply_symm_apply w)
  change _ _ x _ _ := by rw [Metric.self_coeff frame (frame_mem x),norm_one,one_pow,one_mul]

def metric : (bundle line_pure).data.Metric := data.metric

theorem length (z : H 1) :
    metric.lengthSq frame (frame.e.symm z) = Real.exp (-radial 1 z) :=
  (data.length () (frame_mem (lineHomeo.symm z))).trans
    (congrArg (fun w ↦ Real.exp (-radial 1 w)) (lineHomeo.apply_symm_apply z))

def form (z : H 1) : Alg 1 := ppForm OneOne.singleRow
  (matrixOne (metric.lengthSq frame (frame.e.symm z)))

def curvature (z : H 1) : Alg 1 :=
  evaluate frame.domain z (Complex.I • metric.lineTheta frame)

theorem form_eq (z : H 1) : form z = (Real.exp (-radial 1 z) : ℂ) • volume 1 := by
  rw [form,length,pp_matrixOne]

theorem curvature_eq (z : H 1) : curvature z = volume 1 := by
  have hz : z ∈ frame.domain := (curve_domain _ _ _).mpr (mem_univ _)
  have e : Levi.hessian (fun w : H 1 ↦ (radial 1 w : ℂ)) z = matrixOne 1 := by
    apply Matrix.ext
    intro i j
    rw [radial_hessian,ite_eq_left (Subsingleton.elim i j),mul_one]
    rfl
  refine (metric.curvature_of_weight frame hz (radial 1) ?_).trans ?_
  · filter_upwards with w
    rw [Metric.weight,length,Real.log_exp,neg_neg]
  · refine (congrArg (fun M : OneOne.Mat 1 ↦ ppForm OneOne.singleRow M) e).trans ?_
    rw [pp_matrixOne,Complex.ofReal_one,one_smul]

end VariableRatio

end Tangent

end ANNS.ChapterIII.ComplexGeometry
