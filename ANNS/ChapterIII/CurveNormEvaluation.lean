module

public import ANNS.ChapterIII.CurveNormCover

/-! # ANNS III.2.23. The matrix, real metric, fundamental form and curvature in a coordinate frame -/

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

namespace RadialCover

variable {h} {ι : Type} {c t : ℝ} (d : RadialCover h ι c t)

open OneOne

abbrev localMatrix (i : ι) (z : H 1) (hz : z ∈ (h.coord (d.center i)).target) : Mat 1 :=
  evalM ⟨z,(curve_domain _ _ _).mpr hz⟩ 1 (d.metric.M (curveDisplay h (d.center i)))

theorem matrix_eq (i : ι) (z : H 1) (hz : z ∈ (h.coord (d.center i)).target) :
    d.localMatrix i z hz = matrixOne (coefficient c t z) := by
  apply Matrix.ext
  intro j k
  rw [Subsingleton.elim j 0,Subsingleton.elim k 0]
  refine (d.metric.M_value (curveDisplay h (d.center i)) ⟨z,(curve_domain _ _ _).mpr hz⟩ 0 0).trans ?_
  rw [← d.metric.lengthSq_coe]
  exact congrArg Complex.ofReal (d.in_coord i hz)

theorem real_metric (i : ι) (z : H 1) (hz : z ∈ (h.coord (d.center i)).target)
    (u v : H 1) :
    g (d.localMatrix i z hz) u v =
      2*coefficient c t z*((u 0).re * (v 0).re + (u 0).im * (v 0).im) := by
  rw [d.matrix_eq,g_matrixOne]

theorem fundamental (i : ι) (z : H 1) (hz : z ∈ (h.coord (d.center i)).target) :
    ppForm singleRow (d.localMatrix i z hz) = omegaCoeff c t z := by
  rw [d.matrix_eq]
  rfl

def curvatureAt (i : ι) (z : H 1) : Alg 1 :=
  let a := curveDisplay h (d.center i)
  evaluate a.domain z (Complex.I • d.metric.lineTheta a)

theorem curvature_eq (i : ι) (z : H 1) (hz : z ∈ (h.coord (d.center i)).target) :
    d.curvatureAt i z = thetaCoeff c t z := by
  refine d.metric.curvature_of_weight (curveDisplay h (d.center i))
    ((curve_domain _ _ _).mpr hz) (fun y ↦ -Real.log (coefficient c t y)) ?_
  filter_upwards [(h.coord (d.center i)).open_target.eventually_mem hz] with w hw
  exact congrArg (fun u ↦ -Real.log u) (d.in_coord i hw)

theorem proportional_to_form (i : ι) (z : H 1) (hz : z ∈ (h.coord (d.center i)).target) :
    d.curvatureAt i z = ((2*c/t : ℝ) : ℂ) • ppForm singleRow (d.localMatrix i z hz) := by
  rw [d.curvature_eq i z hz,d.fundamental,proportional d.positive (d.target i z hz)]

end RadialCover

end Tangent

end ANNS.ChapterIII.ComplexGeometry
