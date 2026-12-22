module

public import ANNSUedaBridge.FatouBranch

/-! # ANNS III.3.16. Monotone escape in the real direction. -/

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

def Advances (T : ℂ → ℂ) (R : ℝ) : Prop :=
  ∀ z ∈ Half R, z.re + 1/2 ≤ (T z).re

namespace Advances
variable (v : Advances T R)
include v

theorem maps : MapsTo T (Half R) (Half R) := by
  intro z hz
  have h : R < z.re := hz
  change R < (T z).re
  linarith [v z hz]

theorem lower (hz : z ∈ Half R) (n : ℕ) :
    z.re + n/2 ≤ (T^[n] z).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',Nat.cast_succ]
    linarith [v _ (v.maps.iterate n hz)]

theorem shifts (hz : z ∈ Half R) (n : ℕ) : T^[n] z ∈ Half (R + n/2) :=
  lt_of_lt_of_le (add_lt_add_left (show R < z.re from hz) _) (v.lower hz n)

theorem tends (hz : z ∈ Half R) :
    Tendsto (fun n : ℕ => T^[n] z) atTop right := by
  apply tends_right
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (⌈2 * (b-z.re)⌉₊)] with n hn
  have h := (Nat.le_ceil (2 * (b-z.re))).trans (Nat.cast_le.mpr hn)
  linarith [v.lower hz n]

end Advances
end Fatou
end
end ANNS.ChapterIII.Dynamics
