module

public import ANNS.ChapterIII.OhsawaDenseTests

/-! # ANNS III.2.192. Dense solvability in the original flat metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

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
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure
open DisplayProbe
variable {U W : Opens X}

theorem norm_reverse (e : Lighter h k) (m : 0 < M) (a : ∀ x, h.ratio k x ≤ M)
    (u : L2Forms g k p q) :
    ‖u‖ ≤ Real.sqrt M * ‖lowerL2 g e p q u‖ := by
  obtain ⟨v,t,d⟩ := lift_control g e a (lowerL2 g e p q u)
  obtain rfl := lowerL2_injective g e p q t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt m.le]
  exact d

theorem transfer_exact (e : Lighter h k) (m : 0 < M) (a : ∀ x, h.ratio k x ≤ M)
    (w : TestExact g h p q) : TestExact g k p q := by
  intro x hx
  have hy := w ((lowerL2_closed g e x).mpr hx)
  change lowerL2 g e p (q+1) x ∈ closure
    (((embed g h p (q+1)).comp (testD P p q)).range : Set (L2Forms g h p (q+1))) at hy
  change x ∈ closure (((embed g k p (q+1)).comp (testD P p q)).range :
    Set (L2Forms g k p (q+1)))
  rw [Metric.mem_closure_iff] at hy ⊢
  intro ε hε
  have pos := Real.sqrt_pos.mpr m
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hy (ε/Real.sqrt M) (div_pos hε pos)
  refine ⟨_,⟨t,rfl⟩,?_⟩
  rw [dist_eq_norm] at ht ⊢
  refine lt_of_le_of_lt (norm_reverse g e m a _) ?_
  rw [map_sub,LinearMap.comp_apply,lowerL2_apply,mul_comm]
  exact (lt_div_iff₀ pos).mp ht

theorem flat_exact [PreconnectedSpace X] (cpl : g.Complete) (kg : g.Kahler)
    (e : q+1 ≤ n) (w : PatchWeight g e χ) :
    TestExact g (flatLine b) n q := by
  obtain ⟨B,a⟩ := w.bounded
  apply transfer_exact g (h := weightedMetric b w.smooth) _ (Real.exp_pos B) _
    (patch_exact g cpl kg e w)
  · intro x
    rw [weighted_ratio,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (a x).1
  · intro x
    rw [flat_ratio,Real.exp_le_exp]
    exact (a x).2

end ANNS.ChapterIII.Ohsawa.Hartogs

