module

public import ANNS.ChapterIII.OhsawaLogNormalization

/-! # ANNS III.2.196. Agreement near the divisor with the original logarithmic norm. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3010000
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
open ComplexGeometry.AnalyticGeometry
open Cartier Cartier.Twist
variable [T2Space X] [SecondCountableTopology X]
variable {D : Weil.Divisor A.object} (hD : Weil.Effective D)
variable (h : (divisorLine A D).data.Metric) (g : Fundamental.Metric b)
local notation "M₀" => outside A D
local notation "b₀" => Atlas.open_pure b (outside A D)

open ComplexGeometry.AnalyticGeometry.Exhaustion
local notation "s₀" => DivisorMetric.sizeSq (divisorSection hD) h
variable [CompactSpace X]

def normalizedLevel (a : ℝ) : M₀ → ℝ := fun x => normalizedLog a (s₀ x.val)

omit [CompactSpace X] in
theorem normalized_near (a : ℝ) :
    ∃ U : Opens X, (∀ x : X, x ∈ Weil.support D → x ∈ U) ∧
      ∀ x : M₀, x.val ∈ U → normalizedLevel hD h a x = divisorLevel hD h x := by
  have c : Continuous s₀ :=
    continuous_iff_continuousAt.mpr fun x => (section_size_smooth _ h x trivial).continuousAt
  refine ⟨⟨_,isOpen_lt c (continuous_const (y := Real.exp (threshold a - 3)))⟩,?_,?_⟩
  · intro x hx
    change s₀ x < _
    rw [divisor_zero_size hD h x (not_not.mpr hx)]
    exact Real.exp_pos _
  · intro x hx
    apply normalizedLog_near _ hx
    rw [section_size _ h (divisor_nonzero hD) _ x.property]
    exact size_pos _ h _ x.property

include g in
theorem normalized_end_aux (u : ℝ) (p : 0 < u)
    (a : ∀ x : X, s₀ x ≤ u → (centralCurvature h b x).PosDef) :
    StrictEnd (A.openAtlas M₀) (normalizedLevel hD h u) := by
  let L := divisorLine A D
  let F := divisorFrame hD
  have d : A.RealCOn ∞ s₀ univ := section_size_smooth _ h
  have j : EqOn s₀ (size L h F) M₀ := fun x hx => section_size _ h (divisor_nonzero hD) x hx
  let m := normalize L h u d
  have ht : ∀ x ∉ M₀, (centralCurvature m b x).PosDef := by
    intro x hx
    rw [show centralCurvature m b x = _ from unchanged L h d b u
      (by rw [divisor_zero_size hD h x hx]; exact Real.exp_pos _)]
    exact a _ ((divisor_zero_size hD h x hx).trans_le p.le)
  have k := semipositive L h F d j b p (divisor_zero_size hD h)
    (fun x hx => (a x hx).posSemidef)
  have w := strict_log_end L m g F (section_size_smooth _ m)
    (fun x hx => section_size _ m (divisor_nonzero hD) x hx)
    (divisor_zero_size hD m) k ht
  have r : normalizedLevel hD h u = fun x => divisorLevel hD m x + -threshold u := by
    funext x
    change normalizedLog u (s₀ x.val) =
      -Real.log (DivisorMetric.sizeSq (divisorSection hD) m x.val) + -threshold u
    rw [section_size _ m (divisor_nonzero hD) _ x.property]
    exact normalizedLog_size L h F d j u x.property
  rw [r]
  exact w.shift_by b₀ _

end ANNS.ChapterIII.Ohsawa
