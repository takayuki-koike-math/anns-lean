module

public import ANNSUedaBridge.AbelRepelling

/-! # ANNS III.3.16. The sign condition on each ray and uniqueness of its representative. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

variable {a d e : ℂ} {F : ℂ → ℂ}
open Parabolic

/-- A direction is attracting precisely when it has a representative
d with d^k = -1/(ka). -/
theorem ray_iff (hk : 0 < k) (ha : a ≠ 0) :
    (∃ t : ℝ, 0 < t ∧ a*z^k = -(t:ℂ)) ↔
      ∃ d ∈ directions k a, ∃ s : ℝ, 0 < s ∧ z = d * s := by
  have h : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  constructor
  · rintro ⟨t,ht,v⟩
    let s := ((k:ℝ) * t) ^ (k:ℝ)⁻¹
    have hs : 0 < s := by unfold s; positivity
    have u : (s:ℂ)^k = k * (t:ℂ) := by
      have w : s^k = k*t := by
        unfold s
        rw [← Real.rpow_mul_natCast (by positivity),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),Real.rpow_one]
      exact_mod_cast w
    have hu : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    refine ⟨z/s,(mem_directions hk).mpr ?_,s,hs,(div_mul_cancel₀ z hu).symm⟩
    have tne : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [div_pow,u,Parabolic.center]
    field_simp
    linear_combination v
  rintro ⟨d,hd,s,hs,rfl⟩
  refine ⟨(k:ℝ)⁻¹ * s^k,by positivity,?_⟩
  rw [mul_pow,← mul_assoc,dir_sign hk ha hd]
  push_cast
  ring

theorem direction_unique (hk : 0 < k) (ha : a ≠ 0)
    (hd : d ∈ directions k a) (he : e ∈ directions k a)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (w : d*s = e*t) : d = e := by
  have v := congrArg (fun x : ℂ => x^k) w
  rw [mul_pow,mul_pow,(mem_directions hk).mp hd,(mem_directions hk).mp he] at v
  have p : s^k = t^k := by exact_mod_cast mul_left_cancel₀ (center_ne hk ha) v
  have u := (pow_left_inj₀ hs.le ht.le hk.ne').mp p
  subst t
  exact mul_right_cancel₀ (by exact_mod_cast hs.ne' : (s:ℂ) ≠ 0) w

end Fatou
end
end ANNS.ChapterIII.Dynamics
