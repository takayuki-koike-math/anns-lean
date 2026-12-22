module

public import ANNS.ChapterIII.OhsawaTrivialMetric

/-! # ANNS III.2.195. Equations (229) and (230) on a complete Kähler manifold in a trivializing frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2690000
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
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ}
local notation "L" => ProductBundle.bundle A 1
open LocalDolbeault DisplayProbe DisplayProbe.ChernPart
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable (g : Fundamental.Metric b) (hcpl : g.Complete) (hg : g.Kahler)
variable (d : A.RealCOn ∞ ψ univ) (ps : A.PshOn (Plane.ofReal ψ) univ)
local notation "hψ" => weightedMetric b d

include hcpl hg ps

theorem formula_230 (v : Tests L n 1) (hc : 0 < c)
    (hp : ∀ x ∈ support v, (levi b ψ x - (c : ℂ) • g.val x).PosSemidef)
    (u : (dolbeault g hψ n 0).adjoint.domain)
    (hu : u.val ∈ (dolbeault g hψ n 1).ker) :
    ‖⟪u.val,embed g hψ n 1 v⟫_ℂ‖ ^ 2 ≤
      c⁻¹ * ‖embed g hψ n 1 v‖ ^ 2 * ‖(dolbeault g hψ n 0).adjoint u‖ ^ 2 := by
  let κ := (support v).indicator (fun _ => c)
  have hb : SmoothCurvatureLower g hψ κ := by
    intro x
    rw [weighted_curvature]
    by_cases hx : x ∈ support v
    · simpa only [κ,indicator_of_mem hx] using hp x hx
    simpa only [κ,indicator_of_notMem hx,Complex.ofReal_zero,zero_smul,sub_zero]
      using levi_nonneg b d ps x
  have e : ∀ x ∈ support v, c ≤ κ x :=
    fun _ hx => le_of_eq (indicator_of_mem hx (fun _ => c)).symm
  exact estimate_230 g hψ hcpl hg _ hc (indicator_nonneg fun _ _ => hc.le)
    (line_bound_one g hψ hb) (test_data g hψ v e) u hu

/-- Formula (229) in any pure dimension, including dimension two. The
    metric is constructed from the potential. Both the maximal graph and
    the actual equation of currents are included in the conclusion. -/
theorem lemma_2_195 (v : Tests L n 1) (hv : testD L n 1 v = 0)
    (hc : 0 < c) (hp : ∀ x ∈ support v, (levi b ψ x - (c : ℂ) • g.val x).PosSemidef) :
    ∃ a : L2Forms g hψ n 0,
      (a,embed g hψ n 1 v) ∈ (dolbeault g hψ n 0).graph ∧
      (L).currentDbar ⊤ n 0 (asDistribution g hψ n 0 a) = (L).embedForm ⊤ n 1 (testAsForm v) ∧
      ‖a‖ ^ 2 ≤ c⁻¹ * ‖embed g hψ n 1 v‖ ^ 2 := by
  apply line_solution g hψ hcpl hg v hv hc
  · intro x
    rw [weighted_curvature]
    exact levi_nonneg b d ps x
  intro x hx
  rw [weighted_curvature]
  exact hp x hx

end ANNS.ChapterIII.Ohsawa
