module

public import ANNS.ChapterIII.DirectionalLogEstimate

/-! # ANNS III.2.102. Exact equality of the logarithmic number and the germ order at an arbitrary point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder Poles
open scoped ENat Weierstrass
variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] {k m : ℕ} {f : E → ℂ}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem growth_rate {q : E → ℝ} {C : ℝ} (hC : 0 < C)
    (hs : ∀ y,∀ K : ℝ,q y ≤ Real.exp K → u y ≤ (K : WithBot ℝ))
    (hb : ∀ᶠ y in 𝓝 x, q y ≤ C * (‖y-x‖ ^ 2) ^ k) : Rate u x (k:ℝ) := by
  refine ⟨Real.log C,?_⟩
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy he
  apply hs
  rw [logSqDist,← Real.log_pow,Real.exp_add,Real.exp_log (by
      exact pow_pos (pow_pos (norm_sub_pos_iff.mpr he) 2) k),Real.exp_log hC,mul_comm]
  exact hy

theorem order_rate (hf : AnalyticAt ℂ f x) (hk : (k:ℕ∞) ≤ pointOrder (Oka.germAt f x hf)) :
    Rate (single ∘ f) x (k:ℝ) := by
  obtain ⟨C,hC,he⟩ := taylor_bound hf hk
  apply growth_rate (q := fun y ↦ ‖f y‖ ^ 2) (pow_pos hC 2)
  · intro y K h
    change single (f y) ≤ _
    by_cases hy : f y = 0
    · simp [single,hy]
    rw [single,ite_eq_right hy,WithBot.coe_le_coe,
      Real.log_le_iff_le_exp (pow_pos (norm_pos_iff.mpr hy) 2)]
    exact h
  filter_upwards [he] with y hy
  refine (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans_eq ?_
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm k]

theorem number_order [Nontrivial E] (hf : AnalyticAt ℂ f x)
    (hk : pointOrder (Oka.germAt f x hf) = k) :
    number (single ∘ f) x = (k:ℝ) := by
  have hg : IsGreatest (rates (single ∘ f) x) (k:ℝ) :=
    ⟨⟨by positivity,order_rate hf hk.ge⟩,fun _ h ↦ rate_at_most_order hf hk h.2⟩
  exact hg.csSup_eq

theorem number_order_of_ne [Nontrivial E] (hf : AnalyticAt ℂ f x)
    (hn : Oka.germAt f x hf ≠ 0) :
    number (single ∘ f) x = (pointOrder (Oka.germAt f x hf)).toNat := by
  let := noetherian E
  exact number_order hf (ENat.natCast_toNat (mt pointOrder_eq_top.mp hn)).symm

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
