module

public import ANNS.ChapterIII.OhsawaHeavier
public import ANNS.ChapterIII.OhsawaLemma
public import ANNS.ChapterIII.SharpLineLower

/-! # ANNS III.2.193. A positive curvature trace gives top-degree solvability for all L² data. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2160000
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
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {M c : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem bound_trace (t : ∀ x, c ≤ gammaSum g h (le_refl n) x) :
    Bounds g h n n (fun _ => c) := by
  intro a z v hv
  have m := fiber_nonneg ((a.val.baseMetric g).pos _ z.property) (h.eval_posDef a.val z) v
  exact (mul_le_mul_of_nonneg_right (t _) (Complex.nonneg_iff.mp m).1).trans
    (top_bounds g h (le_refl n) a z v hv)

theorem closed_top (v : L2Forms g h p n) : v ∈ (dolbeault g h p n).ker := by
  apply graph_zero.mp
  apply (weak_iff _ _ _ _).mpr
  intro u
  have z : u = 0 := Subtype.ext (degree_vanish b (test_degree u) (Or.inr (lt_add_one n)))
  rw [z,map_zero,map_zero,map_zero,inner_zero_right,inner_zero_left]

theorem solve_top_trace (hcpl : g.Complete) (hg : g.Kahler)
    (hc : 0 < c) (t : ∀ x, c ≤ gammaSum g h (le_refl n) x) (a : n = q+1)
    (v : L2Forms g h (q+1) (q+1)) :
    ∃ u : L2Forms g h (q+1) q, (u,v) ∈ (dolbeault g h (q+1) q).graph ∧
      ‖u‖ ^ 2 ≤ c⁻¹ * ‖v‖ ^ 2 := by
  subst n
  exact Hodge.theorem_2_107 g h hcpl hg hc (bound_trace g t) v (closed_top g v)

theorem solve_top_comparison (hcpl : g.Complete) (hg : g.Kahler) (e : Lighter h k)
    (hm : 0 ≤ M) (a : ∀ x, h.ratio k x ≤ M)
    (hc : 0 < c) (t : ∀ x, c ≤ gammaSum g h (le_refl n) x) (s : n = q+1)
    (v : L2Forms g k (q+1) (q+1)) :
    ∃ u : L2Forms g k (q+1) q, (u,v) ∈ (dolbeault g k (q+1) q).graph ∧
      ‖u‖ ^ 2 ≤ (M * c⁻¹) * ‖v‖ ^ 2 :=
  transfer_estimate g e a hm (inv_nonneg.mpr hc.le) (solve_top_trace g hcpl hg hc t s) v

end ANNS.ChapterIII.Ohsawa
