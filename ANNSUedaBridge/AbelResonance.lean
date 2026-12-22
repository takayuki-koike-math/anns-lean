module

public import ANNSUedaBridge.AbelDynamics
public import ANNSUeda.Suspension.ReturnType

/-! # ANNS III.3.16. Reuse of the return-jet calculation and the permutation of the k directions. -/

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

variable {q : ℕ}

/-- The jet calculation is shared with the suspension, whose period τ
does not occur in the statement. -/
theorem resonance (H : Germ) (u : Parabolic ((H.e : ℂ → ℂ)^[q]) k a) :
    H.multiplier^k = 1 := by
  obtain ⟨b,hb,v⟩ := u.contact
  let S : ANNS.ChapterIV.Suspension.Data := ⟨Complex.I,by simp,H⟩
  exact S.return_resonance (q:=q) hb (v.trans_ne u.ne)

theorem order_dvd (H : Germ) (u : Parabolic ((H.e : ℂ → ℂ)^[q]) k a) :
    orderOf H.multiplier ∣ k := orderOf_dvd_of_pow_eq_one (resonance H u)

theorem permutes (H : Germ) (u : Parabolic ((H.e : ℂ → ℂ)^[q]) k a) :
    BijOn (fun d => H.multiplier*d) (directions k a) (directions k a) := by
  have h : H.multiplier ≠ 0 := H.nonzero
  have t (z : ℂ) : (H.multiplier*z)^k = z^k := by rw [mul_pow,resonance H u,one_mul]
  have v (z : ℂ) :
      H.multiplier * z ∈ directions k a ↔ z ∈ directions k a := by
    rw [mem_directions u.positive,mem_directions u.positive,t]
  refine ⟨fun _ hz => (v _).mpr hz,fun _ _ _ _ e => mul_left_cancel₀ h e,?_⟩
  intro z hz
  exact ⟨_,(v (H.multiplier⁻¹*z)).mp (by rwa [mul_inv_cancel_left₀ h]),
    mul_inv_cancel_left₀ h z⟩

end Fatou
end
end ANNS.ChapterIII.Dynamics
