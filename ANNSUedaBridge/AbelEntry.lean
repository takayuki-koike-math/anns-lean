module

public import ANNSUedaBridge.AbelResonance

/-! # ANNS III.3.16. Any nonvanishing orbit tending to zero escapes in the approximate coordinate. -/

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

theorem inverse_sign (k : ℕ) (a w : ℂ) : zeta k (-a) w = -zeta k a w := by
  rw [zeta,zeta,Parabolic.center,Parabolic.center,mul_neg,div_neg,neg_div]

theorem opposite_petals (hk : 0 < k) (ha : a ≠ 0)
    (hd : d ∈ directions k a) (he : e ∈ directions k (-a)) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    Disjoint (branch k d '' Half R) (branch k e '' Half r) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,t⟩
  have v := branch_left hk (neg_ne_zero.mpr ha) ((mem_directions hk).mp he) (half_ne hr hw)
  rw [t,inverse_sign,branch_left hk ha ((mem_directions hk).mp hd) (half_ne hR hz)] at v
  have h : 0 < w.re := lt_of_le_of_lt hr hw
  rw [← v,Complex.neg_re] at h
  linarith [show R < z.re from hz]

theorem escape_of_return (p : Parabolic F k a)
    (ht : Tendsto (fun n : ℕ => F^[n] z) atTop (𝓝[≠] 0)) :
    Tendsto (fun n : ℕ => zeta k a (F^[n] z)) atTop right := by
  obtain ⟨E,hE,h0,t⟩ := p.translation
  have hv : Tendsto (fun n : ℕ => E (F^[n] z)) atTop (𝓝 0) := by
    simpa only [h0,Function.comp_def] using hE.continuousAt.tendsto.comp
      (ht.mono_right nhdsWithin_le_nhds)
  let s := fun n : ℕ => (zeta k a (F^[n] z)).re
  have b : ∀ᶠ n in atTop, s n + 1/2 ≤ s (n+1) := by
    have v := hv.norm.eventually (gt_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1/2))
    filter_upwards [ht.eventually t,v] with n hn e
    unfold s
    rw [iterate_succ_apply',hn,Complex.add_re,Complex.add_re,Complex.one_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm (E (F^[n] z)))).1]
  apply tends_right
  obtain ⟨N,w⟩ := eventually_atTop.1 b
  rw [Filter.tendsto_atTop]
  intro x
  have h (m : ℕ) : s N + m/2 ≤ s (N+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith [w (N+m) (by omega)]
  filter_upwards [eventually_ge_atTop (N+⌈2*(x-s N)⌉₊)] with m hm
  have d : 2*(x-s N) ≤ ((m-N:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have e := h (m-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ m)] at e
  change x ≤ s m
  linarith

end Fatou
end
end ANNS.ChapterIII.Dynamics
