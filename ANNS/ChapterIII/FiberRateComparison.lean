module

public import ANNS.ChapterIII.FiberExponentialRate

/-! # ANNS III.2.206–208. Invariance of the root threshold and polynomial separation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Rate

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open Set Function Filter Topology
open scoped Real Topology
variable {d f : ℕ → ℝ} {C D a b c : ℝ} {n : ℕ}

theorem Data.mono (h : Data d) (g : Data f) (p : 0 < C)
    (b : ∀ n, 0 < n → d n ≤ C * f n) : alpha d ≤ alpha f := by
  by_contra! t
  obtain ⟨a,q,w⟩ := exists_between t
  have ha := g.nonneg.trans_lt q
  obtain ⟨c,hc,u⟩ := h.lower ha w
  apply q.not_ge
  refine g.lower_le (div_pos hc p) ha ?_
  intro n hn
  rw [div_mul_eq_mul_div,div_le_iff₀' p]
  exact (u n hn).trans (b n hn)

theorem Data.equivalent (h : Data d) (g : Data f) (p : 0 < C) (q : 0 < D)
    (b : ∀ n, 0 < n → d n ≤ C * f n) (c : ∀ n, 0 < n → f n ≤ D * d n) :
    alpha d = alpha f :=
  le_antisymm (h.mono g p b) (g.mono h q c)

/-- A polynomial lower bound suffices for the full radius. -/
theorem Data.of_polynomial (h : Data d) {τ : ℝ} (hc : 0 < C)
    (e : ∀ n : ℕ, 0 < n → C / (n:ℝ)^τ ≤ d n) : alpha d = 1 := by
  have lt : Tendsto (fun n : ℕ => Real.log (n:ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hp,t⟩ := h.subsequence
  have r := ((root_const hc).comp hk.tendsto_atTop).div
    ((lt.comp hk.tendsto_atTop).const_mul τ).rexp (Real.exp_pos _).ne'
  rw [mul_zero,Real.exp_zero,div_one] at r
  refine le_antisymm h.le_one (le_of_tendsto_of_tendsto r t ?_)
  apply Eventually.of_forall
  intro n
  have a : (0:ℝ) < k n := by exact_mod_cast hp n
  have v := Real.rpow_le_rpow (div_pos hc (Real.rpow_pos_of_pos a τ)).le (e _ (hp n))
    (by positivity : 0 ≤ (k n:ℝ)⁻¹)
  rw [Real.div_rpow hc.le (Real.rpow_nonneg a.le _),
    ← Real.rpow_mul a.le,Real.rpow_def_of_pos a] at v
  rw [show Real.log (k n:ℝ) * (τ * (k n:ℝ)⁻¹) = τ * (Real.log (k n:ℝ) / k n) by
    rw [div_eq_mul_inv]; ring] at v
  exact v

end ANNS.ChapterIII.FiberExpansion.Rate

