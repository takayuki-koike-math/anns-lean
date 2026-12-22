module

public import ANNS.ChapterIII.OhsawaRunge
public import ANNS.ChapterIII.OhsawaHartogs

/-! # ANNS III.2.196. A semipositive metric still strictly positive along the zero divisor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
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

include g in
theorem positive_near [CompactSpace X] (d : Continuous s) (p : ∀ x, 0 ≤ s x)
    (t : ∀ x, s x = 0 → (centralCurvature h b x).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, s x ≤ c → (centralCurvature h b x).PosDef := by
  obtain ⟨c,hc,w⟩ := near_zeros L h g d p t
  refine ⟨c,hc,fun x hx => ?_⟩
  have j : (0 : ℂ) < (c : ℂ) := Complex.pos_iff.mpr ⟨hc,rfl⟩
  simpa only [add_sub_cancel] using ((g.property.1 x).smul j).add_posSemidef (w x hx)

include g in
theorem normalize_positive [CompactSpace X] (d : A.RealCOn ∞ s univ)
    (e : EqOn s (size L h F) U) (z : ∀ x ∉ U, s x = 0)
    (p : ∀ x ∉ U, (centralCurvature h b x).PosDef) :
    ∃ m : L.data.Metric, (∀ x, (centralCurvature m b x).PosSemidef) ∧
      ∀ x ∉ U, (centralCurvature m b x).PosDef := by
  have ds : Continuous s := continuous_iff_continuousAt.mpr fun x => (d x trivial).continuousAt
  have hj (x : X) (hx : x ∈ U) : 0 < s x := (e hx).symm ▸ size_pos L h F hx
  have hn (x : X) : 0 ≤ s x := by
    by_cases hx : x ∈ U
    · exact (hj x hx).le
    exact (z x hx).ge
  have hz (x : X) (hx : s x = 0) : (centralCurvature h b x).PosDef :=
    p x fun j => (hj _ j).ne' hx
  obtain ⟨a,q,w⟩ := positive_near L h g ds hn hz
  refine ⟨normalize L h a d,semipositive L h F d e b q z
    (fun x hx => (w x hx).posSemidef),?_⟩
  intro x hx
  rw [unchanged L h d b a (by rw [z x hx]; exact Real.exp_pos _)]
  exact p x hx

end ANNS.ChapterIII.Ohsawa
