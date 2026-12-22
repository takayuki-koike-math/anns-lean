module

public import ANNS.ChapterIII.PointDensityComparison
public import ANNS.ChapterIII.InverseDensityComparison
public import ANNS.ChapterIII.SharpLineInverse

/-! # ANNS III.2.110. Curvature and its pairing in the reference frame of the manifold -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

set_option maxRecDepth 4096

variable (g' : Fundamental.Metric b)

def centralValue (v : P.MixedForm ⊤) (b : A.Pure n) (x : X) : Alg n :=
  values v (Metric.center P b x) (atCenter P b x) 0

def centralWeight (b : A.Pure n) (x : X) : ℂ :=
  evalM (atCenter P b x) 1 (h.M (Metric.center P b x).val) 0 0

def centralCurvature (b : A.Pure n) (x : X) : OneOne.Mat n :=
  curvatureMatrix h (Metric.center P b x).val (atCenter P b x)

theorem centralWeight_pos (b : A.Pure n) (x : X) : 0 < centralWeight h b x :=
  (h.eval_posDef (Metric.center P b x).val (atCenter P b x)).diag_pos

theorem centralCurvature_pos (hp : h.IsPositive) (b : A.Pure n) (x : X) :
    (centralCurvature h b x).PosDef :=
  (positive_curvature_iff h _).mp ((positive_iff_displays h).mp hp _) (atCenter P b x)

theorem central_nakano (v : P.MixedForm ⊤) (x : X) :
    centralValue (nakano g h ⊤ v) b x =
      lineOperator (g.val x) (centralCurvature h b x) (centralValue v b x) := by
  rw [centralValue,nakano_values,line_apply,center_base g P x]
  rfl

theorem point_central (u v : P.MixedForm ⊤) (x : X) :
    point g h u v x = centralWeight h b x *
      metricGram (g.val x) (centralValue u b x) (centralValue v b x) := by
  rw [point_chart g h u v _ (Metric.center_mem P b x)]
  change pointPair g h u v (Metric.center P b x) (atCenter P b x) = _
  rw [pointPair,center_base g P x,fiber,Fin.sum_univ_one,Fin.sum_univ_one]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
