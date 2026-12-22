module

public import ANNS.ChapterIII.OhsawaStarTests

/-! # ANNS III.2.192. The full Kähler energy controls the derivative of the Hodge star. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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

variable {i j : ℕ} {d : X → ℝ}

theorem star_charge (kg : g.Kahler) (w : Bounds g h p (q+1) d) (r : ∀ x, 0 ≤ d x)
    (e : n-(q+1) = i) (f : n-p = j) (a : Tests P p (q+1)) :
    ‖embed g h i (j+1) (testD P i j (starTest g P p (q+1) e f a))‖ ^ 2 ≤
      ‖embed g h p (q+2) (testD P p (q+1) a)‖ ^ 2 +
      ‖embed g h p q (testB g h p q a)‖ ^ 2 := by
  rw [embed_norm_sq,embed_norm_sq,embed_norm_sq,testD_val,testD_val,testB_val]
  have ic := congrArg Complex.re (energy_identity g h kg (test_compact a))
  rw [Complex.ofReal_re,Complex.add_re,Complex.ofReal_re] at ic
  rw [ic]
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (sq_nonneg _) ?_) ?_
  · change l2Norm g h (anti P ⊤ (starE g P ⊤ a.val)) ^ 2 ≤
      l2Norm g h (starE g P ⊤ (anti P ⊤ (starE g P ⊤ a.val))) ^ 2
    rw [star_l2]
  have hi : Integrable (point g h (nakano g h ⊤ a.val) a.val) (dV g) :=
    point_integrable g h (Or.inr (test_compact a))
  refine le_trans ?_ (integral_re hi).le
  apply integral_nonneg
  intro x
  change 0 ≤ (point g h (nakano g h ⊤ a.val) a.val x).re
  simpa only [zero_mul] using bounds_apply g h (zero_bound g w r) (test_degree a) x

theorem star_decay (kg : g.Kahler) (w : Bounds g h p (q+1) d) (r : ∀ x, 0 ≤ d x)
    (e : n-(q+1) = i) (f : n-p = j) {a : ℕ → Tests P p (q+1)}
    (ha : Tendsto (fun l => embed g h p (q+2) (testD P p (q+1) (a l))) atTop (𝓝 0))
    (hb : Tendsto (fun l => embed g h p q (testB g h p q (a l))) atTop (𝓝 0)) :
    Tendsto (fun l => embed g h i (j+1)
      (testD P i j (starTest g P p (q+1) e f (a l)))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hu := ((ha.norm.pow 2).add (hb.norm.pow 2)).sqrt
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_zero] at hu
  refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) hu
  exact Real.le_sqrt_of_sq_le (star_charge g kg w r e f (a l))

end ANNS.ChapterIII.Ohsawa.Hartogs


