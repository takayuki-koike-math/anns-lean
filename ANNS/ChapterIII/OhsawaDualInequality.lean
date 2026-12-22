module

public import ANNS.ChapterIII.OhsawaExactTransfer

/-! # ANNS III.2.192. A Poincaré inequality for the coclosed compact dual tests. -/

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

theorem exact_orthogonal (e : TestExact g h p q) {v : Tests P p (q+1)}
    (hv : testB g h p q v = 0)
    {u : L2Forms g h p (q+1)} (hu : u ∈ (Hodge.dolbeault g h p (q+1)).ker) :
    ⟪embed g h p (q+1) v,u⟫_ℂ = 0 := by
  let S := ((embed g h p (q+1)).comp (testD P p q)).range
  have he : closure (S : Set (L2Forms g h p (q+1))) ⊆
      {z | ⟪embed g h p (q+1) v,z⟫_ℂ = 0} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    rintro _ ⟨t,rfl⟩
    have hi := (weak_iff g h _ _).mp (smooth_in_domain g h t) v
    rw [hv,map_zero,inner_zero_left] at hi
    exact hi
  exact he (e hu)

theorem dual_inequality (e : TestExact g h p q)
    (a : ∀ z : L2Forms g h p (q+2), ∃ y : L2Forms g h p (q+1),
      (y,z) ∈ (Hodge.dolbeault g h p (q+1)).graph ∧ ‖y‖ ≤ c * ‖z‖)
    (v w : Tests P p (q+1)) (hv : testB g h p q v = 0) :
    ‖⟪embed g h p (q+1) v,embed g h p (q+1) w⟫_ℂ‖ ≤
      (‖embed g h p (q+1) v‖ * c) * ‖embed g h p (q+2) (testD P p (q+1) w)‖ := by
  obtain ⟨y,hy,hb⟩ := a (embed g h p (q+2) (testD P p (q+1) w))
  have hm := (Hodge.dolbeault g h p (q+1)).graph.sub_mem (smooth_in_domain g h w) hy
  rw [Prod.mk_sub_mk,sub_self] at hm
  have hi := exact_orthogonal g e hv (graph_zero.mp hm)
  rw [inner_sub_right,sub_eq_zero] at hi
  rw [hi,mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem flat_inequality [PreconnectedSpace X] (cpl : g.Complete) (kg : g.Kahler)
    (r : BoundedTrace g) (s : n = q+2) (e : q+1 ≤ n) (w : PatchWeight g e χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v a : Tests L₀ n (q+1), testB g (flatLine b) n q v = 0 →
      ‖⟪embed g (flatLine b) n (q+1) v,embed g (flatLine b) n (q+1) a⟫_ℂ‖ ≤
      (‖embed g (flatLine b) n (q+1) v‖ * C) *
        ‖embed g (flatLine b) n (q+2) (testD L₀ n (q+1) a)‖ := by
  subst n
  obtain ⟨C,hC,a⟩ := exercise_2_193_ii g cpl kg r (q := q+1) rfl
  exact ⟨C,hC,dual_inequality g (flat_exact g cpl kg e w) a⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
