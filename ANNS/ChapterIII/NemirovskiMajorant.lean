module

public import ANNS.ChapterIII.NemirovskiBound

/-! # ANNS III.2.191. A level-independent integrable majorant for the Monge–Ampère expression. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1890000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Filter Function
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {ψ g : X → ℝ} {x y : X} {a b t : ℝ}
variable {V W U K M : Set X}
open Real (smoothTransition)
open MeasureTheory
variable {s r C : ℝ} {n : ℕ}
variable {P Q : X → ℝ}
variable (c : Continuous ψ) (k : IsCompact (slab ψ a)) (hc : Continuous P) (hd : Continuous Q)

theorem weight_abs (a : ℝ) (n : ℕ) (t : ℝ) : |weight a n t| ≤ |lower a t| := by
  rw [weight,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (upper_abs _ _)

theorem boundary_majorant {R : ℝ} (hp : 0 ≤ R)
    (u : |deriv (upper n) t * t| ≤ C) (h : |s| ≤ R * |t|) :
    |deriv (weight a n) t * s| ≤ |deriv (lower a) t| * |s| + |lower a t| * (R*C) := by
  rw [weight_deriv,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (upper_abs _ _)) (abs_nonneg _)
  rw [mul_assoc,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [mul_left_comm,← abs_mul]
  exact mul_le_mul_of_nonneg_left u hp

def expression (b : ℝ → ℝ) (ψ P Q : X → ℝ) (x : X) : ℝ :=
  b (ψ x)^2 * P x + b (ψ x) * (deriv b (ψ x) * Q x)

def majorant (a R C : ℝ) (ψ P Q : X → ℝ) (x : X) : ℝ :=
  |lower a (ψ x)|^2 * |P x| + |lower a (ψ x)| *
    (|deriv (lower a) (ψ x)| * |Q x| + |lower a (ψ x)| * (R*C))

include c hc hd in
theorem expression_continuous {b : ℝ → ℝ} (u : ContDiff ℝ ∞ b) :
    Continuous (expression b ψ P Q) :=
  (((u.continuous.comp c).pow 2).mul hc).add
    ((u.continuous.comp c).mul (((continuous_derivative u).comp c).mul hd))

include c hc hd in
theorem majorant_continuous (a R C : ℝ) : Continuous (majorant a R C ψ P Q) := by
  have p := ((lower_smooth a).continuous.comp c).abs
  have z := ((continuous_derivative (lower_smooth a)).comp c).abs
  exact ((p.pow 2).mul hc.abs).add
    (p.mul ((z.mul hd.abs).add (p.mul continuous_const)))

omit [TopologicalSpace X] in
theorem expression_off (p : x ∉ strip ψ a) :
    expression (weight a n) ψ P Q x = 0 := by
  simp [expression,weight_off (show ψ x ∉ Ioo (-a) 0 from p)]

omit [TopologicalSpace X] in
theorem expression_bound {R : ℝ} (hp : 0 ≤ R)
    (u : |deriv (upper n) (ψ x) * ψ x| ≤ C) (h : |Q x| ≤ R * |ψ x|) :
    ‖expression (weight a n) ψ P Q x‖ ≤ majorant a R C ψ P Q x := by
  rw [Real.norm_eq_abs,expression,majorant]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (weight_abs _ _ _) _) (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul (weight_abs _ _ _) (boundary_majorant hp u h) (abs_nonneg _) (abs_nonneg _)

omit [TopologicalSpace X] in
theorem expression_stable (a : ℝ) (ψ P Q : X → ℝ) (x : X) :
    ∀ᶠ n : ℕ in atTop, expression (weight a n) ψ P Q x =
      (strip ψ a).indicator (expression (lower a) ψ P Q) x := by
  by_cases h : x ∈ strip ψ a
  · filter_upwards [weight_stable a h.2] with n hn
    rw [indicator_of_mem h,expression,expression,hn.1,hn.2]
  exact Eventually.of_forall fun _ => (expression_off h).trans (indicator_of_notMem h _).symm

end ANNS.ChapterIII.Nemirovski
