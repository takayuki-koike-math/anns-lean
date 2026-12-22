module

public import ANNS.ChapterIII.OhsawaTraceWeight

/-! # ANNS III.2.193(ii). Top degree estimate in the constant metric from a bounded strictly subharmonic potential. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2750000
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
open Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open Wirtinger
local notation "L" => ProductBundle.bundle A 1
variable {M : ℝ} (g : Fundamental.Metric b)
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

def BoundedTrace {b : A.Pure n} (g : Fundamental.Metric b) : Prop :=
  ∃ (ψ : X → ℝ) (M c : ℝ), A.RealCOn ∞ ψ univ ∧ (∀ x, |ψ x| ≤ M) ∧
    0 < c ∧ ∀ x, c ≤ traceLevi g ψ x

theorem flat_top (hcpl : g.Complete) (hg : g.Kahler)
    (d : A.RealCOn ∞ ψ univ) (m : ∀ x, |ψ x| ≤ M)
    (hc : 0 < c) (t : ∀ x, c ≤ traceLevi g ψ x)
    (s : n = q+1) (v : L2Forms g (flatLine b) (q+1) (q+1)) :
    ∃ u : L2Forms g (flatLine b) (q+1) q,
      (u,v) ∈ (dolbeault g (flatLine b) (q+1) q).graph ∧
      ‖u‖ ^ 2 ≤ Real.exp (2*M) * c⁻¹ * ‖v‖ ^ 2 := by
  let d' := add_const_smooth d M
  have e : Lighter (weightedMetric b d') (flatLine b) := by
    intro x
    rw [weighted_ratio,Real.exp_le_one_iff]
    linarith [(abs_le.mp (m x)).1]
  have a (x) : (weightedMetric b d').ratio (flatLine b) x ≤ Real.exp (2*M) := by
    rw [flat_ratio,Real.exp_le_exp]
    linarith [(abs_le.mp (m x)).2]
  apply solve_top_comparison g hcpl hg e (Real.exp_pos _).le a hc _ s v
  intro x
  rw [weighted_trace,traceLevi,levi_shift b d]
  exact t x

theorem exercise_2_193_ii (hcpl : g.Complete) (hg : g.Kahler)
    (h : BoundedTrace g) (s : n = q+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : L2Forms g (flatLine b) (q+1) (q+1),
      ∃ u : L2Forms g (flatLine b) (q+1) q,
        (u,v) ∈ (dolbeault g (flatLine b) (q+1) q).graph ∧ ‖u‖ ≤ C * ‖v‖ := by
  obtain ⟨f,N,a,d,k,pa,t⟩ := h
  refine ⟨Real.sqrt (Real.exp (2*N) * a⁻¹),by positivity,fun v => ?_⟩
  obtain ⟨u,w,e⟩ := flat_top g hcpl hg d k pa t s v
  refine ⟨u,w,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact e

end ANNS.ChapterIII.Ohsawa
