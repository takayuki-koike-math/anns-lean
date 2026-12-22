module

public import ANNS.ChapterIII.OhsawaCost
public import ANNS.ChapterIII.PointwiseErrorCharge

/-! # ANNS III.2.195. Nakano lower bounds arising from scalar curvature bounds, without strict positivity everywhere. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
variable {c : ℝ} {κ : X → ℝ} {K : Set X}

theorem line_bound (q : ℕ) (hb : SmoothCurvatureLower g h κ) :
    ChargeBound g h n (q+1) (degreeFactor (q+1) κ) := by
  intro v x
  have l := g.property.1 x
  have a := centralWeight_pos h b x
  have m : ofType n (q+1) (centralValue v.val b x) := degree_center (test_degree v) b x 0
  have e : (g.val x - g.val x).PosSemidef := by rw [sub_self]; exact Matrix.PosSemidef.zero
  have v' := charge_dominates (q:=q) (ε:=κ x) (δ:=0) (R:=centralCurvature h b x)
    l e a le_rfl (by simpa using hb x) m
  change _ * (_ * (metricGram _ (lineOperator _ _ (centralValue v.val b x)) _).re) ≤ _ at v'
  rw [atFibre_norm_sq,charge,point_central,point_central,central_nakano]
  rw [line_scalar l m, metricGram,map_smul,gram_smul,← Complex.ofReal_natCast,
    Complex.re_ofReal_mul] at v'
  rw [Complex.mul_re,← (Complex.pos_iff.mp a).2,zero_mul,sub_zero]
  unfold chargeError at v'
  rw [mul_zero,zero_mul,add_zero] at v'
  rw [degreeFactor]
  exact le_trans (le_of_eq (by unfold metricGram; ring)) v'

theorem line_bound_one (hb : SmoothCurvatureLower g h κ) : ChargeBound g h n 1 κ := by
  have d : degreeFactor 1 κ = κ := funext fun x => by simp [degreeFactor]
  simpa only [d] using line_bound g h 0 hb

end ANNS.ChapterIII.Ohsawa

