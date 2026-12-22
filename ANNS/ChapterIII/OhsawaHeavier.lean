module

public import ANNS.ChapterIII.LiftToHeavierMetric
public import ANNS.ChapterIII.LineL2Maximal

/-! # ANNS III.2.193. Lifting L² Dolbeault graph estimates through a bounded change of metric. -/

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

theorem lift_control (e : Lighter h k) (a : ∀ x, h.ratio k x ≤ M)
    (v : L2Forms g h p q) :
    ∃ u : L2Forms g k p q, lowerL2 g e p q u = v ∧ ‖u‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨d,w⟩ := Represents.square g h (sectionOf_rep g h v)
  have z : Integrable (scaledMass g h k v) (dV g) :=
    d.bdd_mul (ratio_cont h k).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_pos (h.ratio_pos k x)]
        exact a x)
  obtain ⟨u,r⟩ := lift_exists g e z
  refine ⟨u,r,?_⟩
  have t := (scaledMass_of_lower g e u).2
  rw [r] at t
  rw [← t,← w,← integral_const_mul]
  exact integral_mono z (d.const_mul M) fun x =>
    mul_le_mul_of_nonneg_right (a x) (sq_nonneg _)

theorem transfer_estimate (e : Lighter h k) (a : ∀ x, h.ratio k x ≤ M)
    (hm : 0 ≤ M) (hc : 0 ≤ c)
    (s : ∀ v : L2Forms g h p (q+1), ∃ u : L2Forms g h p q,
      (u,v) ∈ (dolbeault g h p q).graph ∧ ‖u‖ ^ 2 ≤ c * ‖v‖ ^ 2)
    (v : L2Forms g k p (q+1)) :
    ∃ u : L2Forms g k p q,
      (u,v) ∈ (dolbeault g k p q).graph ∧ ‖u‖ ^ 2 ≤ (M * c) * ‖v‖ ^ 2 := by
  obtain ⟨f,t,r⟩ := s (lowerL2 g e p (q+1) v)
  obtain ⟨u,b',d⟩ := lift_control g e a f
  refine ⟨u,(lowerL2_graph g e u v).mp (by rwa [b']),?_⟩
  have bnd := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_lowerL2 g e v) 2) hc
  rw [mul_assoc M]
  exact d.trans (mul_le_mul_of_nonneg_left (r.trans bnd) hm)

end ANNS.ChapterIII.Ohsawa
