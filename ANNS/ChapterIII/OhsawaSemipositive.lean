module

public import ANNS.ChapterIII.OhsawaLineBound
public import ANNS.ChapterIII.OhsawaData

/-! # ANNS III.2.195. Distributional solution of the weighted top-degree problem for a semipositive line bundle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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
open LocalDolbeault DisplayProbe DisplayProbe.ChernPart
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable (hcpl : g.Complete) (hg : g.Kahler)

include hcpl hg

theorem top_solve (v : Tests P n (q+1)) (hv : testD P n (q+1) v = 0)
    (hc : 0 < c) (hn : ∀ x, 0 ≤ κ x) (hb : SmoothCurvatureLower g h κ)
    (hp : ∀ x ∈ support v, c ≤ κ x) :
    ∃ f, (f,embed g h n (q+1) v) ∈ (dolbeault g h n q).graph ∧
      P.currentDbar ⊤ n q (asDistribution g h n q f) = P.embedForm ⊤ n (q+1) (testAsForm v) ∧
      ‖f‖ ^ 2 ≤ (((q+1:ℕ):ℝ) * c)⁻¹ * ‖embed g h n (q+1) v‖ ^ 2 := by
  have j : 0 < ((q+1:ℕ):ℝ) := by positivity
  obtain ⟨f,e,d⟩ := solve g h hcpl hg _ (test_kernel g h v hv) (mul_pos j hc)
    (fun x => mul_nonneg j.le (hn x)) (line_bound g h q hb)
    (test_data g h v (fun x hx => mul_le_mul_of_nonneg_left (hp x hx) j.le))
  exact ⟨f,e,as_current g h hcpl v e,d⟩

theorem line_solution (v : Tests P n 1) (hv : testD P n 1 v = 0)
    (hc : 0 < c) (hn : ∀ x, (centralCurvature h b x).PosSemidef)
    (hp : ∀ x ∈ support v,
      (centralCurvature h b x - (c : ℂ) • g.val x).PosSemidef) :
    ∃ f, (f,embed g h n 1 v) ∈ (dolbeault g h n 0).graph ∧
      P.currentDbar ⊤ n 0 (asDistribution g h n 0 f) = P.embedForm ⊤ n 1 (testAsForm v) ∧
      ‖f‖ ^ 2 ≤ c⁻¹ * ‖embed g h n 1 v‖ ^ 2 := by
  let κ := (support v).indicator (fun _ => c)
  have hb : SmoothCurvatureLower g h κ := by
    intro x
    by_cases hx : x ∈ support v
    · simpa only [κ,indicator_of_mem hx] using hp x hx
    simpa only [κ,indicator_of_notMem hx,Complex.ofReal_zero,zero_smul,sub_zero] using hn x
  have e : ∀ x ∈ support v, c ≤ κ x := by
    intro x hx
    exact le_of_eq (indicator_of_mem hx (fun _ => c)).symm
  simpa only [Nat.zero_add,Nat.cast_one,one_mul] using top_solve g h hcpl hg (q:=0) v hv hc
    (indicator_nonneg fun _ _ => hc.le) hb e

end ANNS.ChapterIII.Ohsawa

