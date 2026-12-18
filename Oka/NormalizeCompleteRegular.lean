module

public import Oka.Normalization

/-! Orthogonal completion to a regular element in a reduced Noetherian ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Third
variable {R : Type} [CommRing R]

/-- Double annihilator of a principal ideal. -/
def doubleAnn (x : R) : Ideal R where
  carrier := {y | ∀ z : R, z * x = 0 → z * y = 0}
  zero_mem' := fun _ _ => mul_zero _
  add_mem' := fun h k z e => by rw [mul_add,h z e,k z e,add_zero]
  smul_mem' := fun r _ h z e => by rw [smul_eq_mul,mul_left_comm,h z e,mul_zero]

variable [IsReduced R]

theorem orthogonal_sum {x y z : R} (h : x * y = 0) (e : z * (x+y) = 0) :
    z * x = 0 ∧ z * y = 0 := by
  have t : z * x = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    calc
      (z*x)^2 = z*x * (z*(x+y)) - z^2 * (x*y) := by ring
      _ = 0 := by rw [e,h,mul_zero,mul_zero,sub_zero]
  rw [mul_add,t,zero_add] at e
  exact ⟨t,e⟩

theorem doubleAnn_lt {x y : R} (h : x * y = 0) (e : y ≠ 0) :
    doubleAnn x < doubleAnn (x+y) := by
  refine lt_iff_le_not_ge.mpr ⟨fun _ t z hz => t z (orthogonal_sum h hz).1,?_⟩
  intro k
  have i : y ∈ doubleAnn (x+y) := fun _ hz => (orthogonal_sum h hz).2
  have j : y * y = 0 := k i y ((mul_comm y x).trans h)
  exact e (eq_zero_of_pow_eq_zero (n := 2) (by rwa [sq]))

/-- Extend an element to a non-zero-divisor by adding an orthogonal one.
Ascending chains of double annihilators terminate. -/
theorem complete_regular [IsNoetherianRing R] (x : R) :
    ∃ y : R, x * y = 0 ∧ x+y ∈ nonZeroDivisors R := by
  have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    IsNoetherian.wf (inferInstance : IsNoetherian R R)
  suffices t : ∀ J : Ideal R, ∀ z : R, x*z = 0 → doubleAnn (x+z) = J →
      ∃ y : R, x * y = 0 ∧ x+y ∈ nonZeroDivisors R from t _ 0 (mul_zero _) rfl
  intro J
  induction J using wf.induction with
  | h J ih =>
    intro z h he
    subst J
    by_cases e : x+z ∈ nonZeroDivisors R
    · exact ⟨z,h,e⟩
    rw [mem_nonZeroDivisors_iff_right] at e
    push Not at e
    obtain ⟨t,ht,hn⟩ := e
    apply ih (doubleAnn (x+z+t)) (doubleAnn_lt ((mul_comm _ _).trans ht) hn) (z+t)
    · rw [mul_add,h,zero_add,mul_comm]
      exact (orthogonal_sum h ht).1
    · rw [add_assoc]
end Oka.Grauert.Normalize
