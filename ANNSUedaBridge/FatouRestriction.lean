module

public import ANNSUedaBridge.FatouShift

/-! # ANNS III.3.16. A petal can be chosen in any prescribed neighbourhood. -/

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

namespace Lifted
variable (u : Lifted F k d E R)
include u

theorem shrink (h : R ≤ r) : Lifted F k d E r :=
  ⟨u.pos.trans_le h,u.regular.mono (image_mono (half_lower h)),
    fun z hz => u.advances z (half_lower h hz),fun z hz => u.conjugacy z (half_lower h hz)⟩

theorem petal (p : Parabolic F k a) (hd : d^k = center k a) :
    Petal F (branch k d '' Half R) :=
  (branch_chart p.positive p.ne hd u.pos.le).petal u.advances u.conjugacy u.regular

theorem coordinate (p : Parabolic F k a) (hd : d^k = center k a)
    (w : Coordinate (shift (E ∘ branch k d)) (Half R) Φ) :
    Coordinate F (branch k d '' Half R) (Φ ∘ zeta k a) :=
  (branch_chart p.positive p.ne hd u.pos.le).abel u.advances u.conjugacy w

end Lifted

theorem tail_inside (hk : 0 < k) (d : ℂ) (hU : U ∈ 𝓝 (0:ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, R ≤ r → branch k d '' Half r ⊆ U := by
  obtain ⟨R,p,t⟩ := on_half ((branch_limit hk d).eventually
    (show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ U from hU))
  exact ⟨R,p,fun _ h => image_subset_iff.mpr fun z hz => t z (half_lower h hz)⟩

end Fatou
end
end ANNS.ChapterIII.Dynamics
