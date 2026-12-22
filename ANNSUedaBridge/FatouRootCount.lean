module

public import ANNSUedaBridge.FatouDirections

/-! # ANNS III.3.16. Exactly k distinct attracting directions. -/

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

variable {F G f g : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

open Parabolic
variable {d e : ℂ}

open Polynomial

def directions (k : ℕ) (a : ℂ) : Finset ℂ := nthRootsFinset k (center k a)

theorem mem_directions (hk : 0 < k) : d ∈ directions k a ↔ d^k = center k a :=
  mem_nthRootsFinset hk _

theorem dir_ne (hk : 0 < k) (ha : a ≠ 0) (hd : d^k = center k a) : d ≠ 0 :=
  fun h => center_ne hk ha (hd.symm.trans (by rw [h,zero_pow hk.ne']))

theorem directions_card (hk : 0 < k) (ha : a ≠ 0) : (directions k a).card = k := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (center k a) hk
  have hn := dir_ne hk ha hd
  refine Eq.trans ?_ (Complex.isPrimitiveRoot_exp k hk.ne').card_nthRootsFinset
  apply Finset.card_bij (fun x _ => x / d)
  · intro x hx
    rw [mem_nthRootsFinset hk,div_pow,(mem_directions hk).mp hx,hd,div_self (center_ne hk ha)]
  · exact fun _ _ _ _ h => (div_left_inj₀ hn).mp h
  intro x hx
  refine ⟨x*d,(mem_directions hk).mpr ?_,mul_div_cancel_right₀ _ hn⟩
  rw [mul_pow,(mem_nthRootsFinset hk _).mp hx,one_mul,hd]

theorem dir_sign (hk : 0 < k) (ha : a ≠ 0) (hd : d ∈ directions k a) :
    a*d^k = -((k:ℂ)⁻¹) := by
  have t : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [(mem_directions hk).mp hd,Parabolic.center]
  field_simp

end Fatou
end
end ANNS.ChapterIII.Dynamics
