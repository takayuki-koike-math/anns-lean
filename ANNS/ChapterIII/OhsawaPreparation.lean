module

public import ANNS.ChapterIII.OhsawaUniform

/-! # ANNS III.2.194. Simultaneous choice of the metric, approximation neighborhood and support band. -/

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

def band (s : X → ℝ) (t : ℝ) := s ⁻¹' Icc t (2*t)

structure Prepared (h : L.data.Metric) (F : L.data.Frame U)
    (g : Fundamental.Metric b) (s : X → ℝ) (t c : ℝ) (W : Opens X) : Prop where
  positive : 0 < t
  lower : 0 < c
  inside : W ≤ U
  far : ∀ x ∈ W, 2*t < s x
  unit : ∀ x ∈ W, size L h F x = 1
  off : band s t ⊆ U
  small : ∀ x ∈ band s t, size L h F x < 1
  nonnegative : ∀ x, (centralCurvature h b x).PosSemidef
  bound : ∀ x ∈ band s t, (centralCurvature h b x - (c : ℂ) • g.val x).PosSemidef

theorem prepare [CompactSpace X] (d : A.RealCOn ∞ s univ) (e : EqOn s (size L h F) U)
    (z : ∀ x ∉ U, s x = 0) (p : ∀ x ∉ U, (centralCurvature h b x).PosDef)
    (k : IsCompact K) (i : K ⊆ U) :
    ∃ (m : L.data.Metric) (t c : ℝ) (W : Opens X), K ⊆ W ∧ Prepared L m F g s t c W := by
  have ds : Continuous s := continuous_iff_continuousAt.mpr fun x => (d x trivial).continuousAt
  have hj (x : X) (hx : x ∈ U) : 0 < s x := (e hx).symm ▸ size_pos L h F hx
  have hn (x : X) : 0 ≤ s x := by
    by_cases hx : x ∈ U
    · exact (hj x hx).le
    exact (z x hx).ge
  have hz (x : X) (hx : s x = 0) : (centralCurvature h b x).PosDef :=
    p x fun j => (hj _ j).ne' hx
  obtain ⟨c,hc,q⟩ := near_zeros L h g ds hn hz
  obtain ⟨r,hr,f⟩ := min_positive k ds.continuousOn (fun x hx => hj x (i hx))
  let a := min r c
  have ha := lt_min hr hc
  let t := Real.exp (threshold a - 3) / 4
  have ht : 0 < t := by unfold t; positivity
  have hl : 2*t < Real.exp (threshold a - 3) := by
    unfold t
    linarith [Real.exp_pos (threshold a - 3)]
  have hw := hl.trans (small_range ha)
  let W : Opens X := ⟨{x | a/2 < s x},isOpen_lt continuous_const ds⟩
  have wi : W ≤ U := by
    intro x hx
    by_contra j
    exact ((half_pos ha).trans hx).ne' (z x j)
  have oi : band s t ⊆ U := by
    intro x hx
    by_contra j
    exact (ht.trans_le hx.1).ne' (z x j)
  refine ⟨normalize L h a d,t,c,W,fun x hx =>
    (half_lt_self ha).trans_le ((min_le_left _ _).trans (f x hx)),ht,hc,wi,
    fun _ hx => hw.trans hx,fun _ hx => size_unit L h F d e ha (wi hx) (le_of_lt hx),
    oi,fun x hx => size_small L h F d e a (oi hx) (hx.2.trans_lt hl),?_,?_⟩
  · apply semipositive L h F d e b ha z
    intro x hx
    have v := (g.property.1 x).posSemidef.smul
      (show (0 : ℂ) ≤ (c : ℂ) from Complex.nonneg_iff.mpr ⟨hc.le,rfl⟩)
    simpa only [sub_add_cancel] using (q x (hx.trans (min_le_right _ _))).add v
  intro x hx
  rw [unchanged L h d b a (hx.2.trans_lt hl)]
  exact q x (hx.2.trans ((hw.trans (half_lt_self ha)).le.trans (min_le_right _ _)))

end ANNS.ChapterIII.Ohsawa

