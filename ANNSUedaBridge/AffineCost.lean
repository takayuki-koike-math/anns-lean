module

public import ANNSUedaBridge.AffineProduct

/-! # ANNS V.4.10. Uniform absorption of all fiber derivatives in the weighted perturbation. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open Wirtinger Levi UedaLevi
namespace Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z v : E} {q : E → ℂ} {s t : E → ℝ} {a ε : ℝ}


def cost (M : ℝ) := 12 + 7 * M
def step (M : ℝ) := (4 * cost M)⁻¹

theorem step_pos {M : ℝ} (hM : 0 ≤ M) : 0 < step M := by unfold step cost; positivity

theorem absorption (A B C M : ℝ) (hM : 0 ≤ M) :
    A^2 / 2 - cost M * (B^2+C ^ 2) ≤
      A^2 - M*C ^ 2 - 3*(B^2+C ^ 2) - 3*(B+C)*(A+M*C) := by
  unfold cost
  nlinarith only [sq_nonneg (A-3*(B+C)),sq_nonneg (B-C),
    mul_nonneg hM (sq_nonneg (B-C)),mul_nonneg hM (sq_nonneg B),
    mul_nonneg hM (sq_nonneg C)]

/-- Conditions on a base test. A = |dz| and C = |df|, in an adapted chart. -/
structure Test (q : E → ℂ) (t : E → ℝ) (z v : E) (A M : ℝ) : Prop where
  limit : t z ≤ 2
  grad : ‖formD t z v‖ ≤ A + M * ‖D (co q) z v‖
  levi : value t z v = A^2 - M * ‖D (co q) z v‖^2

theorem weighted_value (h : Pluriharmonic.At q z) (k : ContDiffAt ℝ 2 t z)
    {A M : ℝ} (hM : 0 ≤ M) (ht : Test q t z v A M) (hp : 0 ≤ t z) :
    weight (sq 1 q) z * (A^2 / 2 - cost M * energy q z v) ≤
      value (weight (sq 1 q) * t) z v := by
  have hs := one_pos.trans_le (sq_pos q z)
  have hw := weight_pos hs
  have hv := energy_pos q z v
  apply le_trans _ (product_value (power_smooth (sq_smooth h.1 _) hs (-(3/2))) k v)
  have h₁ : -(3/2) * weight (sq 1 q) z * energy q z v * 2 ≤
      value (weight (sq 1 q)) z v * t z :=
    (mul_le_mul_of_nonpos_left ht.limit (by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hw.le) hv)).trans
      (mul_le_mul_of_nonneg_right (weight_lower h v) hp)
  have h₂ := mul_le_mul (weight_size h v) ht.grad (norm_nonneg _)
    ((norm_nonneg _).trans (weight_size h v))
  have h₃ := mul_le_mul_of_nonneg_left
    (absorption A ‖D q z v‖ ‖D (co q) z v‖ M hM) hw.le
  rw [ht.levi]
  unfold energy weight at *
  linarith only [h₁,h₂,h₃]

theorem compensated (h : Pluriharmonic.At q z) (k : ContDiffAt ℝ 2 t z)
    {A M : ℝ} (hM : 0 ≤ M) (ht : Test q t z v A M) (hp : 0 ≤ t z) :
    weight (sq 1 q) z * (energy q z v / 4 + step M * A^2 / 2) ≤
      value (root (sq 1 q) + step M • (weight (sq 1 q) * t)) z v := by
  have hs := one_pos.trans_le (sq_pos q z)
  have hw : ContDiffAt ℝ 2 (weight (sq 1 q) * t) z :=
    (power_smooth (sq_smooth h.1 _) hs _).mul k
  rw [plus (t := step M • (weight (sq 1 q) * t)) (root_smooth (sq_smooth h.1 _) hs) (hw.const_smul (step M)),scaled hw]
  apply le_trans _ (add_le_add (lower h v) (mul_le_mul_of_nonneg_left
    (weighted_value h k hM ht hp) (step_pos hM).le))
  apply le_of_eq
  have H : 0 < cost M := by unfold cost;positivity
  unfold step
  field_simp
  ring

end Calculus

end
end ANNS.ChapterV.Affine
