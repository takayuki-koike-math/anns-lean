module

public import ANNSUedaBridge.AffinePowers

/-! # ANNS V.4.10. Formulas (379) and (380), including all positive regularizations. -/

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


def root (s : E → ℝ) (z : E) := Real.sqrt (s z)

theorem root_smooth {k : WithTop ℕ∞} (h : ContDiffAt ℝ k s z)
    (hs : 0 < s z) : ContDiffAt ℝ k (root s) z := h.sqrt hs.ne'

theorem root_value (h : ContDiffAt ℝ 2 s z) (hs : 0 < s z) (v : E) :
    4 * root s z ^ 3 * value (root s) z v =
      2 * s z * value s z v - ‖formD s z v‖^2 := by
  have hq : root s z ^ 2 = s z := Real.sq_sqrt hs.le
  have he : root s = power s (1/2) :=
    funext fun _ => Real.sqrt_eq_rpow _
  rw [he,power_value h hs,← he]
  have hn : root s z ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  rw [← hq]
  field_simp
  ring

/-- With q = w − conj f, D(co q) = −df, so the cross term here
is the plus sign of ANNS (379) and (380). -/
theorem regularized (h : Pluriharmonic.At q z) (hp : 0 < sq ε q z) (v : E) :
    4 * root (sq ε q) z ^ 3 * value (root (sq ε q)) z v =
      2 * ε * energy q z v + ‖cross q z v‖^2 := by
  rw [root_value (sq_smooth h.1 _) hp,sq_value h]
  have e := parallelogram h ε v
  unfold sq modulus at *
  linarith

theorem formula_379 (h : Pluriharmonic.At q z) (hp : q z ≠ 0) (v : E) :
    value (fun z => ‖q z‖) z v = ‖cross q z v‖^2 / (4 * ‖q z‖^3) := by
  have hn : 0 < ‖q z‖ := norm_pos_iff.mpr hp
  have hs : 0 < sq 0 q z := by unfold sq modulus;positivity
  have e : root (sq 0 q) = fun z => ‖q z‖ := by
    ext w
    simp [root,sq,modulus]
  have he := regularized h hs v
  rw [e,mul_zero,zero_mul,zero_add,mul_comm] at he
  exact (eq_div_iff (by positivity)).mpr he

theorem formula_380 (h : Pluriharmonic.At q z) (v : E) :
    4 * root (sq 1 q) z ^ 3 * value (root (sq 1 q)) z v =
      2 * energy q z v + ‖cross q z v‖^2 := by
  simpa only [mul_one] using regularized h (one_pos.trans_le (sq_pos q z)) v

end Calculus

end
end ANNS.ChapterV.Affine
