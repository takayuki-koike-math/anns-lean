module

public import ANNS.ChapterIII.KazamaIntegerDistance

/-! # ANNS III.2.204. Real lifts in turns for small unitary transitions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate

open Set Filter Function
open scoped Real Topology
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

abbrev Torus := Additive Circle
abbrev point (t : Torus) : ℂ := t.toMul.val

theorem point_injective : Injective point :=
  fun _ _ e => Additive.toMul.injective (Subtype.ext e)

theorem point_add (z w : Torus) : point (z + w) = point z * point w := rfl
theorem point_sub (z w : Torus) : point (z - w) = point z / point w := by
  change point z * _ = _
  rw [div_eq_mul_inv]
theorem point_norm (z : Torus) : ‖point z‖ = 1 := Circle.norm_coe _

def turn : ℝ →+ Torus where
  toFun t := Additive.ofMul ⟨Kazama.phase t,mem_sphere_zero_iff_norm.mpr (Kazama.phase_norm t)⟩
  map_zero' := by
    apply point_injective
    change Kazama.phase 0 = 1
    simp [Kazama.phase]
  map_add' x y := by
    apply point_injective
    rw [point_add]
    change Kazama.phase (x+y) = Kazama.phase x * Kazama.phase y
    rw [Kazama.phase,Kazama.phase,Kazama.phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem point_turn (t : ℝ) : point (turn t) = Kazama.phase t := rfl

theorem turn_onto : Surjective turn := by
  intro z
  obtain ⟨t,ht⟩ := Circle.exp_surjective z.toMul
  refine ⟨t / (2*π),point_injective ?_⟩
  rw [point_turn,Kazama.phase]
  change _ = z.toMul.val
  rw [← ht,Circle.coe_exp]
  congr 1
  push_cast
  have hn : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem small_lift (z : Torus) : ∃ x : ℝ, turn x = z ∧ 4 * |x| ≤ ‖point z - 1‖ := by
  obtain ⟨t,rfl⟩ := turn_onto z
  refine ⟨t - round t,point_injective (Kazama.phase_shift t _),?_⟩
  have h := (Kazama.delta_bounds t 1).1
  rw [Nat.cast_one,one_mul,Kazama.intDist_eq,Kazama.delta,pow_one] at h
  rw [norm_sub_rev]
  exact h

def angle (z : Torus) := (small_lift z).choose

theorem turn_angle (z : Torus) : turn (angle z) = z := (small_lift z).choose_spec.1

theorem angle_bound (z : Torus) : 4 * |angle z| ≤ ‖point z - 1‖ :=
  (small_lift z).choose_spec.2

theorem turn_eq_zero {a : ℝ} (h : turn a = 0) (ha : |a| < 1) : a = 0 := by
  have e : Kazama.phase a = 1 := congrArg point h
  rw [Kazama.phase,Complex.exp_eq_one_iff] at e
  obtain ⟨k,hk⟩ := e
  have p : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have t : a = (k:ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_intCast] using mul_right_cancel₀ p hk
  rw [t] at ha ⊢
  have l : |k| < (1 : ℤ) := by exact_mod_cast ha
  rw [abs_lt] at l
  have h₀ : k = 0 := by omega
  rw [h₀,Int.cast_zero]

theorem angle_add {x y : Torus} (hx : ‖point x - 1‖ ≤ 1) (hy : ‖point y - 1‖ ≤ 1)
    (hz : ‖point (x + y) - 1‖ ≤ 1) :
    angle x + angle y = angle (x + y) := by
  apply sub_eq_zero.mp
  apply turn_eq_zero
  · rw [map_sub,map_add,turn_angle,turn_angle,turn_angle,sub_self]
  have h := abs_sub (angle x + angle y) (angle (x+y))
  linarith [abs_add_le (angle x) (angle y),angle_bound x,angle_bound y,angle_bound (x+y)]

end ANNS.ChapterIII.UedaEstimate
