module

public import ANNS.ChapterIII.PoincareChartOverlap
public import ANNS.ChapterIII.PositiveLine
public import ANNS.ChapterIII.MetricPositive

/-! # ANNS v1.2 p.516. The descended tangent metric has curvature minus its fundamental form -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.PoincareDescent

open ANNS.ChapterIII.Uniformization (unit inside center flip flip_zero flip_self flip_flip
  flip_mem flip_analytic denominator)

open ComplexTangent Atlas Tangent FubiniStudy
open Hypersurface (plane)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)


open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
variable [ConnectedSpace X]

/-- On the original space with its atlas written in uniformizing coordinates. -/
def cover : RadialCover (pure hp u) X (-1) 2 where
  center := id
  cover x := ⟨x,(pure hp u).mem x⟩
  positive := by norm_num
  target i z hz := (FubiniStudy.disk_iff z).mpr (lift_inside hp u (index hp u i) hz)
  change i j x hi hj :=
    coefficient_change hp u (i:=index hp u j) (j:=index hp u i) (x:=x) hj hi

def descended : (bundle (pure hp u)).data.Metric := (cover hp u).metric

variable (i : X) {z : H 1}

theorem local_length (hz : z ∈ ((pure hp u).coord i).target) :
    (descended hp u).lengthSq (curveDisplay (pure hp u) i)
        (((pure hp u).coord i).symm z) = 2 / (1 - ‖z 0‖^2)^2 :=
  ((cover hp u).in_coord i hz).trans (poincare_coeff z)

/-- The metric downstairs reads exactly as the Poincaré metric upstairs. -/
theorem from_disk (hz : z ∈ ((pure hp u).coord i).target) :
    (descended hp u).lengthSq (curveDisplay (pure hp u) i) (((pure hp u).coord i).symm z) =
      poincare.lengthSq (curveDisplay disk_pure origin) (diskChart.symm z) :=
  ((cover hp u).in_coord i hz).trans
    (poincareCover.in_coord () ((disk_target z).mpr (lift_inside hp u (index hp u i) hz))).symm

theorem curvature (hz : z ∈ ((pure hp u).coord i).target) :
    (cover hp u).curvatureAt i z = -omegaCoeff (-1) 2 z :=
  ((cover hp u).curvature_eq i z hz).trans (poincare_ratio (lift_inside hp u (index hp u i) hz))

theorem formula (hz : z ∈ ((pure hp u).coord i).target) :
    (cover hp u).curvatureAt i z =
      ((-2 / (1 - ‖z 0‖^2)^2 : ℝ) : ℂ) • volume 1 :=
  ((cover hp u).curvature_eq i z hz).trans (formula_153 (lift_inside hp u (index hp u i) hz))

theorem negative (hz : z ∈ ((pure hp u).coord i).target) :
    Fundamental.Positive (-(cover hp u).curvatureAt i z) := by
  rw [curvature hp u i hz,neg_neg,← (cover hp u).fundamental i z hz]
  exact (Fundamental.positive_iff _).mpr
    ((descended hp u).eval_posDef (curveDisplay (pure hp u) i) ⟨z,(curve_domain _ _ _).mpr hz⟩)

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
