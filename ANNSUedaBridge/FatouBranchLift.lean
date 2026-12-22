module

public import ANNSUedaBridge.FatouBranchRatio

/-! # ANNS III.3.16. Lifting the approximate translation through a prescribed branch. -/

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

variable {E : ℂ → ℂ}

theorem lift (p : Parabolic F k a) (hd : d^k = center k a)
    (ht : Tendsto (fun z => T z-z) right (𝓝 1))
    (hu : ∀ᶠ z in right, zeta k a (F (branch k d z)) = T z) :
    ∀ᶠ z in right, F (branch k d z) = branch k d (T z) := by
  have hk := p.positive
  have hn := dir_ne hk p.ne hd
  have t := (quotient_limit p hn).div (branch_ratio k hn ht) one_ne_zero
  rw [div_one] at t
  filter_upwards [hu,t.eventually (root_isolated hk),increment_small ht,half_right 0]
    with z eqn h ⟨v,_⟩ hz
  have u : T z ≠ 0 := by
    apply half_ne (R:=0) le_rfl
    change 0 < (T z).re
    linarith [show 0 < z.re from hz]
  have w : F (branch k d z) ^ k = branch k d (T z) ^ k := by
    rw [branch_power hk hd u,← eqn,zeta,div_div_cancel₀ (center_ne hk p.ne)]
  have c : F (branch k d z) / branch k d (T z) = 1 := by
    simp only [Pi.div_apply] at h
    rw [div_div_div_cancel_right₀ (branch_ne hn z)] at h
    apply h
    rw [div_pow,w,div_self (pow_ne_zero k (branch_ne hn _))]
  exact (div_eq_one_iff_eq (branch_ne hn _)).mp c

end Fatou
end
end ANNS.ChapterIII.Dynamics
