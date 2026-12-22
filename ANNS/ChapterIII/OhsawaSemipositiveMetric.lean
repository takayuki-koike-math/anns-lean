module

public import ANNS.ChapterIII.OhsawaNormalizedMetric

/-! # ANNS III.2.194. Semipositivity of the modified metric through the entire transition region. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable (L : HolBundle.Object A 1) (h : L.data.Metric) (g : Fundamental.Metric b)
open ComplexGeometry.AnalyticGeometry.Exhaustion
open Plurisubharmonic.PotentialCurrent
variable (F : L.data.Frame U) {a : ℝ} {s : X → ℝ}

variable (d : A.RealCOn ∞ s univ) (e : EqOn s (size L h F) U)

include e in
theorem level_curvature (b : A.Pure n) (a : ℝ) (hx : x ∈ U) :
    centralCurvature (normalize L h a d) b x =
      levi b (rise a ∘ (fun z => -Real.log (size L h F z))) x := by
  rw [curvature_in_frame L _ F b hx]
  apply levi_near
  filter_upwards [U.isOpen.eventually_mem hx] with z hz
  change -Real.log (size L (normalize L h a d) F z) = rise a (-Real.log (size L h F z))
  rw [size_normalize,e hz,Real.log_mul (Real.exp_pos _).ne' (size_pos L h F hz).ne',
    Real.log_exp,← translate_upper a (size_pos L h F hz)]
  ring

include e in
theorem interior_semipositive (b : A.Pure n) (a : ℝ) (hx : x ∈ U)
    (p : (centralCurvature h b x).PosSemidef) :
    (centralCurvature (normalize L h a d) b x).PosSemidef := by
  rw [level_curvature L h F d e b a hx]
  rw [curvature_in_frame L h F b hx] at p
  let t : X → ℝ := fun z => -Real.log (size L h F z)
  have u : ContDiffAt ℝ ∞ (size L h F ∘ (b.coord x).symm) (b.coord x x) :=
    (Atlas.realC_iff (b.admitted x) (b.mem x)).mp (size_smooth L h F x hx)
  have j : (size L h F ∘ (b.coord x).symm) (b.coord x x) ≠ 0 := by
    rw [Function.comp_apply,(b.coord x).left_inv (b.mem x)]
    exact (size_pos L h F hx).ne'
  have v : ContDiffAt ℝ 2 (t ∘ (b.coord x).symm) (b.coord x x) :=
    (u.log j).neg.of_le (by simp)
  exact rise_levi a v p

include e in
theorem interior_flat (b : A.Pure n) (p : 0 < a) (hx : x ∈ U) (v : a/2 < s x) :
    centralCurvature (normalize L h a d) b x = 0 := by
  rw [curvature_in_frame L _ F b hx]
  refine (levi_near (t:=fun _ => (0 : ℝ)) b ?_).trans (levi_const b x 0)
  filter_upwards [U.isOpen.eventually_mem hx,
    (d x trivial).continuousAt.eventually (lt_mem_nhds v)] with z hz ht
  simp only [size_unit L h F d e p hz ht.le,Real.log_one,neg_zero]

include e in
theorem semipositive (b : A.Pure n) (p : 0 < a) (z : ∀ x ∉ U, s x = 0)
    (l : ∀ x, s x ≤ a → (centralCurvature h b x).PosSemidef) (x : X) :
    (centralCurvature (normalize L h a d) b x).PosSemidef := by
  by_cases hx : x ∈ U
  · rcases le_or_gt (s x) a with u|u
    · exact interior_semipositive L h F d e b a hx (l x u)
    rw [interior_flat L h F d e b p hx ((half_lt_self p).trans u)]
    exact Matrix.PosSemidef.zero
  rw [unchanged L h d b a (by rw [z x hx]; exact Real.exp_pos _)]
  exact l x ((z x hx).trans_le p.le)

end ANNS.ChapterIII.Ohsawa
