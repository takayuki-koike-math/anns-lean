module

public import ANNSUedaBridge.SmallCyclesPeriod

/-! # ANNS III.3.14–15, IV.7.4. Arbitrarily small complete orbits with a prescribed lower bound on the period. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


structure CycleAt (f : ℂ → ℂ) (w : ℂ) : Prop where
  pos : 0 < minimalPeriod f w
  nonzero : ∀ j : ℕ, f^[j] w ≠ 0

structure Small (f : ℂ → ℂ) (c : ℕ → ℂ) : Prop where
  cycle : ∀ k, CycleAt f (c k)
  periods : Tendsto (fun k => minimalPeriod f (c k)) atTop atTop
  shrinks : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ j : ℕ, ‖f^[j] (c k)‖ < ε

namespace Normalized
variable (h : Normalized P d μ)
include h

theorem small_cycle (hu : ‖μ‖ = 1) (hm : Aperiodic μ)
    (ha : 1 < A) (hc : Cremer d A μ) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ w : ℂ, CycleAt (value P) w ∧ N < minimalPeriod (value P) w ∧
      ∀ j : ℕ, ‖(value P)^[j] w‖ < ε := by
  obtain ⟨K,hK,hKA⟩ := exists_between ha
  obtain ⟨r,hr,hq⟩ := h.ratio hu hK
  obtain ⟨t,ht,hv⟩ := Metric.eventually_nhds_iff_ball.mp (h.large_period hm N)
  let ρ := min ε (min r t)
  have hρ : 0 < ρ := lt_min he (lt_min hr ht)
  obtain ⟨n,hn,hs⟩ := hc.index hρ 0
  obtain ⟨w,hw,hle,hp⟩ := h.formula_257 hm hn
  have hb : A^n * ‖w‖ < ρ :=
    (mul_le_mul_of_nonneg_left hle (pow_nonneg (zero_lt_one.trans ha).le n)).trans_lt hs
  have hh (j : ℕ) : ‖(value P)^[j] w‖ < ρ := by
    rw [← hp.iterate_mod_apply j]
    obtain ⟨a,b,c⟩ := orbit_bound hK hKA hρ
      (fun y hy => hq y (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      hb (Nat.mod_lt j hn).le
    exact a.trans_lt (b.trans_le c)
  have ht' : w ∈ ball (0:ℂ) t := mem_ball_zero_iff.mpr
    ((hh 0).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨w,⟨hp.minimalPeriod_pos hn,avoids_origin h.fixed hw hp hn⟩,hv w ht' hw n hn hp,
    fun j => (hh j).trans_le (min_le_left _ _)⟩

end Normalized

end
end ANNS.ChapterIII.SmallCycles
