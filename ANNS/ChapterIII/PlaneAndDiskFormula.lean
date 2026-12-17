module

public import ANNS.ChapterIII.PlaneAndDisk

/-! # ANNS III.2.23. Euclidean and Poincaré metrics and their Chern curvatures -/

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

theorem example_2_23_ii (z : ℂ) :
    euclidean.lengthSq (curveDisplay line_pure 0) z = 1 / 2 ∧
    (∀ u v : H 1, OneOne.g (euclideanCover.localMatrix () (lineHomeo z) (mem_univ _)) u v =
      (u 0).re * (v 0).re + (u 0).im * (v 0).im) ∧
    euclideanCover.curvatureAt () (lineHomeo z) = 0 := by
  refine ⟨(euclideanCover.length () (x := z) (mem_univ _)).trans (flat_coeff _),?_,?_⟩
  · intro u v
    rw [euclideanCover.real_metric,flat_coeff]
    ring
  · rw [euclideanCover.curvature_eq _ _ (mem_univ _),flat]

theorem example_2_23_iii (z : disk) :
    poincare.lengthSq (curveDisplay disk_pure origin) z = 2 / (1 - ‖z.val‖^2)^2 ∧
    (∀ u v : H 1, OneOne.g (poincareCover.localMatrix () (diskChart z)
      (diskChart.map_source (disk_source z))) u v =
        (4 / (1 - ‖z.val‖^2)^2) * ((u 0).re * (v 0).re + (u 0).im * (v 0).im)) ∧
    poincareCover.curvatureAt () (diskChart z) =
      ((-2 / (1 - ‖z.val‖^2)^2 : ℝ) : ℂ) • volume 1 ∧
    poincareCover.curvatureAt () (diskChart z) =
      -ppForm OneOne.singleRow (poincareCover.localMatrix () (diskChart z)
        (diskChart.map_source (disk_source z))) := by
  have hz := diskChart.map_source (disk_source z)
  have h0 : diskChart z 0 = z.val := rfl
  have h1 : ‖diskChart z 0‖ < 1 := (disk_target _).mp hz
  refine ⟨(poincareCover.length () (x := z) (disk_source z)).trans
    (poincare_coeff (diskChart z)),?_,?_,?_⟩
  · intro u v
    rw [poincareCover.real_metric,poincare_coeff,h0]
    ring
  · exact (poincareCover.curvature_eq _ _ hz).trans (formula_153 h1)
  · rw [poincareCover.curvature_eq _ _ hz,poincareCover.fundamental,poincare_ratio h1]

end Tangent

end ANNS.ChapterIII.ComplexGeometry
