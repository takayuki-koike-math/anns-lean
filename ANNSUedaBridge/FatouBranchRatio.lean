module

public import ANNSUedaBridge.FatouLogChange

/-! # ANNS III.3.16. A step cannot switch branches at infinity. -/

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

theorem branch_ratio (k : ℕ) (hd : d ≠ 0)
    (h : Tendsto (fun z => T z-z) right (𝓝 1)) :
    Tendsto (fun z => branch k d (T z) / branch k d z) right (𝓝 1) := by
  have t := ((log_increment h).const_mul (-(k:ℂ)⁻¹)).cexp
  rw [mul_zero,Complex.exp_zero] at t
  apply t.congr'
  filter_upwards with z
  rw [mul_sub,Complex.exp_sub,branch,branch,mul_div_mul_left _ _ hd]

theorem root_isolated (hk : 0 < k) :
    ∀ᶠ y in 𝓝 (1:ℂ), y^k = 1 → y = 1 := by
  let A := (Polynomial.nthRootsFinset k (1:ℂ)).erase 1
  have hv : (1:ℂ) ∈ (A : Set ℂ)ᶜ := by simp [A]
  filter_upwards [A.finite_toSet.isClosed.isOpen_compl.mem_nhds hv] with y hy
  intro t
  by_contra he
  exact hy (Finset.mem_erase.mpr ⟨he,(Polynomial.mem_nthRootsFinset hk _).mpr t⟩)

theorem along (hk : 0 < k) (hd : d ≠ 0) :
    Tendsto (branch k d) right (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨branch_limit hk d,Eventually.of_forall fun z => branch_ne hd z⟩

theorem quotient_limit (p : Parabolic F k a) (hd : d ≠ 0) :
    Tendsto (fun z => F (branch k d z) / branch k d z) right (𝓝 1) := by
  have t := (p.analytic.dslope (0:ℂ)).continuousAt.tendsto.comp (branch_limit p.positive d)
  rw [dslope_same,p.first] at t
  apply t.congr'
  filter_upwards with z
  rw [comp_apply,eq_div_iff (branch_ne hd z),mul_comm,Jet.slope,p.zero,sub_zero]

end Fatou
end
end ANNS.ChapterIII.Dynamics
