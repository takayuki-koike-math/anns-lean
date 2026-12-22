module

public import ANNSUeda.Suspension.FiniteAverage

/-! # ANNS IV.7. Periodic germs linearize, with no larger exceptional period. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


namespace Germ
variable (G : Germ)

theorem iterate_deriv (n : ℕ) : HasDerivAt ((G.e : ℂ → ℂ)^[n]) (G.multiplier ^ n) 0 := by
  induction n with
  | zero => simpa only [pow_zero,iterate_zero] using hasDerivAt_id (0:ℂ)
  | succ n ih =>
    have k : HasDerivAt ((G.e : ℂ → ℂ)^[n]) (G.multiplier ^ n) (G.e 0) := by
      rw [G.fixed]; exact ih
    rw [pow_succ,iterate_succ]
    exact k.comp 0 (G.regular _ G.zero).differentiableAt.hasDerivAt

theorem root_of_identity {n : ℕ} (hi : (G.e : ℂ → ℂ)^[n] =ᶠ[𝓝 (0:ℂ)] id) :
    G.multiplier ^ n = 1 :=
  (G.iterate_deriv n).deriv.symm.trans
    (hi.deriv_eq.trans (hasDerivAt_id (0:ℂ)).deriv)

theorem periodic_linearizes (p : G.Periodic) : G.Linearizable := by
  obtain ⟨n,hn,hi⟩ := p
  have h := G.root_of_identity hi
  let a := fun w => (n:ℂ)⁻¹ * G.meanSum n w
  have hc : AnalyticAt ℂ a 0 := analyticAt_const.mul (G.mean_analytic n)
  have hd : deriv a 0 = 1 :=
    ((G.mean_deriv n).const_mul (n:ℂ)⁻¹).deriv.trans
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'))
  obtain ⟨b,hb⟩ := Germ.represents hc (by simp [a,G.mean_zero]) (hd.trans_ne one_ne_zero)
  refine ⟨b,by unfold multiplier; rw [hb,hd],?_⟩
  filter_upwards [hi] with t ht
  rw [hb]
  unfold a
  rw [G.mean_identity h (show (G.e : ℂ → ℂ)^[n] t = t from ht),mul_left_comm]

theorem periodic_iff {n : ℕ} (hn : 0 < n) (h : G.multiplier ^ n = 1) :
    G.Periodic ↔ (G.e : ℂ → ℂ)^[n] =ᶠ[𝓝 0] id :=
  ⟨fun b => G.iterate_id (G.periodic_linearizes b) h,fun e => ⟨n,hn,e⟩⟩

end Germ

end
end ANNS.ChapterIV.Suspension
