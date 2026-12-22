module

public import ANNS.ChapterIII.ChernCommonForms

/-! # ANNS III.2.146, (202)–(204). Symmetry for two compactly supported divisors in the current realization -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.ChernProduct

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}


open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory AnalyticGeometry
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

variable {V' : X → Type} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℂ (V' x)]
    [TopologicalSpace (TotalSpace (H 1) V')] {Q : Presentation A V' 1}

theorem wedge_commute (h : P.Metric) (l : Q.Metric) :
    wedge (curvature h) (curvature l) = wedge (curvature l) (curvature h) := by
  have e : (wedge (curvature h) (curvature l)).val =
      (wedge (curvature l) (curvature h)).val := by
    funext a
    have t := wedge_comm (curvature_type h a.val) (curvature_type l a.val)
    norm_num at t
    exact t
  exact (show ∀ u v : (line A).BaseForm ⊤,u.val = v.val → u = v from by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl) _ _ e

variable {b : A.Pure n} [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (G : Fundamental.Metric b)

def intersection (h : P.Metric) (l : Q.Metric) :=
  Hodge.integral G (wedge (curvature h) (curvature l))

theorem symmetric (h : P.Metric) (l : Q.Metric) : intersection G h l = intersection G l h :=
  congrArg (Hodge.integral G) (wedge_commute h l)

open DivisorMetric DivisorMetric.CompactSupport
variable [T2Space X] [SecondCountableTopology X] {D E : Weil.Divisor A.object}
    {h : (divisorBundle D).data.Metric} {l : (divisorBundle E).data.Metric}

theorem integral_common (ha : CompactSupport.Adapted D h) {η : ScalarForm A} (hc : ClosedTest η) :
    integrate D b ha.intrinsic_support (inFrames (divisorBundle D).data η) =
      Hodge.integral G (wedge (curvature h) η) := by
  rw [formula_201_base G ha (inFrames_closed hc)]
  exact integral_congr_ae (Eventually.of_forall (value_wedge G (h.chernReal ⊤) η))

theorem divisor_value (ha : CompactSupport.Adapted D h) (l : Q.Metric) :
    integrate D b ha.intrinsic_support (inFrames (divisorBundle D).data (curvature l)) =
      intersection G h l := integral_common G ha (curvature_closed l)

include G in
theorem divisor_symmetry (ha : CompactSupport.Adapted D h) (hb : CompactSupport.Adapted E l) :
    integrate D b ha.intrinsic_support (inFrames (divisorBundle D).data (curvature l)) =
      integrate E b hb.intrinsic_support (inFrames (divisorBundle E).data (curvature h)) :=
  (divisor_value G ha l).trans ((symmetric G h l).trans (divisor_value G hb h).symm)

end ANNS.ChapterIII.ComplexGeometry.ChernProduct