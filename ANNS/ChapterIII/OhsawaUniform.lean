module

public import ANNS.ChapterIII.OhsawaSemipositiveMetric

/-! # ANNS III.2.194. A single curvature lower bound valid on a small sublevel of the section norm. -/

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

theorem min_positive {Z : Type} [TopologicalSpace Z] {B : Set Z} (k : IsCompact B)
    {v : Z → ℝ} (d : ContinuousOn v B) (p : ∀ x ∈ B, 0 < v x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ B, c ≤ v x := by
  rcases B.eq_empty_or_nonempty with z|u
  · exact ⟨1,one_pos,by simp [z]⟩
  obtain ⟨x,hx,e⟩ := k.exists_isMinOn u d
  exact ⟨v x,p x hx,fun _ hz => e hz⟩

theorem uniform [CompactSpace X] (d : Continuous s)
    {f : X → Fin n → ℝ} (e : ∀ i, Continuous (fun x => f x i))
    (p : ∀ x, 0 ≤ s x) (t : ∀ x, s x = 0 → ∀ i, 0 < f x i) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, s x ≤ c → ∀ i, c ≤ f x i := by
  let u : X × Fin n → ℝ := fun y => s y.1 + max (f y.1 y.2) 0
  have j : Continuous u := by
    have v : Continuous (fun y : X × Fin n => f y.1 y.2) :=
      continuous_prod_of_discrete_right.mpr e
    exact (d.comp continuous_fst).add (v.max continuous_const)
  have h (y : X × Fin n) (_ : y ∈ (univ : Set (X × Fin n))) : 0 < u y := by
    rcases (p y.1).eq_or_lt with b|b
    · exact add_pos_of_nonneg_of_pos (p _) (lt_max_of_lt_left (t _ b.symm _))
    exact add_pos_of_pos_of_nonneg b (le_max_right _ _)
  obtain ⟨c,hc,m⟩ := min_positive isCompact_univ j.continuousOn h
  refine ⟨c/2,half_pos hc,fun x hx i => ?_⟩
  have h : c ≤ s x + max (f x i) 0 := m (x,i) trivial
  rcases max_choice (f x i) 0 with e|e <;> linarith

theorem eigen_pos (x : X) (p : (centralCurvature h b x).PosDef) (i : Fin n) :
    0 < eigenvalue g h x i := by
  rw [eigenvalue_center]
  exact eigen_positive _ p i

theorem curvature_lower (x : X) (p : ∀ i, c ≤ eigenvalue g h x i) :
    (centralCurvature h b x - (c : ℂ) • g.val x).PosSemidef := by
  let a := (Metric.center L.data b x).val
  let z := atCenter L.data b x
  have e : KodairaEmbedding.Lower (g.val x) (centralCurvature h b x) (-c) := by
    rw [← center_base g L.data x]
    apply lower_of_eigen ((a.baseMetric g).pos z z.property) (curvature_hermitian h a z)
    intro i
    rw [neg_neg]
    exact (p i).trans_eq (eigenvalue_center g h x i)
  rwa [KodairaEmbedding.Lower,Complex.ofReal_neg,neg_smul,← sub_eq_add_neg] at e

theorem near_zeros [CompactSpace X] (d : Continuous s) (p : ∀ x, 0 ≤ s x)
    (t : ∀ x, s x = 0 → (centralCurvature h b x).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, s x ≤ c →
      (centralCurvature h b x - (c : ℂ) • g.val x).PosSemidef := by
  obtain ⟨c,hc,e⟩ := uniform d (continuous_eigenvalue g h) p
    (fun x hx => eigen_pos L h g x (t x hx))
  exact ⟨c,hc,fun x hx => curvature_lower L h g x (e x hx)⟩

end ANNS.ChapterIII.Ohsawa
