import ANNS.ChapterIII.SurfaceMetrics

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open TopologicalSpace CategoryTheory CategoryTheory.Limits
open HolBundle Bidegree Bidegree.WithFrame

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


open ProjectiveMetric

example (i : Fin 2) (z : H 1) :
    fs.lengthSq (tangentChart i) ((patch i).symm z) =
      1 / (2 * Real.pi * (1 + ‖z 0‖ ^ 2)^2) :=
  fs_value i z

example : integral omega = 1 ∧ integral chern = 2 :=
  ⟨integral_fs, integral_chern⟩

example (z : ℂ) : Tangent.euclideanCover.curvatureAt () (Atlas.lineHomeo z) = 0 :=
  (Tangent.example_2_23_ii z).2.2

example (z : Tangent.disk) :
    Tangent.poincareCover.curvatureAt () (Tangent.diskChart z) =
      ((-2 / (1 - ‖z.val‖^2)^2 : ℝ) : ℂ) • volume 1 :=
  (Tangent.example_2_23_iii z).2.2.1

example : ¬ ∃ t : ℂ, ∀ z : H 1, Tangent.VariableRatio.curvature z =
    t • Tangent.VariableRatio.form z :=
  Tangent.VariableRatio.remark_2_24_nonconstant
