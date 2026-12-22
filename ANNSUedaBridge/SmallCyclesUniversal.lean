module

public import ANNSUedaBridge.SmallCyclesBaire

/-! # ANNS III.3.14–15, IV.7.4. One residual set for all degrees and all exponential factors. -/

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

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {θ : Angles}

theorem Cremer.mono {B : ℝ} (hc : Cremer d B μ) (ha : 0 ≤ A) (hab : A ≤ B) :
    Cremer d A μ := by
  refine cremer_iff.mpr fun ε hε => (cremer_iff.mp hc ε hε).mono fun n hn =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab n) ?_) hn
  exact Real.rpow_nonneg (norm_nonneg _) _

def universal : Set Angles := {a | Aperiodic (rot a) ∧
  ∀ d : ℕ, 2 ≤ d → ∀ A : ℝ, 1 < A → Cremer d A (rot a)}

theorem universal_residual : universal ∈ residual Angles := by
  have hi : ∀ᶠ a in residual Angles, ∀ d k : ℕ, Cremer (d+2) (k:ℝ) (rot a) :=
    eventually_countable_forall.mpr fun d =>
      eventually_countable_forall.mpr fun k => cremer_residual (by omega) k
  filter_upwards [aperiodic_residual,hi] with a ha he
  refine ⟨ha,fun d hd A hA => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt A
  have hc := he (d-2) n
  rw [Nat.sub_add_cancel hd] at hc
  exact hc.mono (zero_le_one.trans hA.le) hn.le

theorem universal_uncountable : ¬universal.Countable := residual_uncountable universal_residual

theorem universal_polynomials {a : Angles} (ha : a ∈ universal)
    (h : Normalized P d (rot a)) :
    (∃ c, Small (value P) c) ∧
      ∀ G : Germ, (G.e : ℂ → ℂ) =ᶠ[𝓝 0] value P → ¬ G.Linearizable := by
  obtain ⟨c,hc⟩ := h.cycles (rot_norm a) ha.1 (one_lt_two (α := ℝ)) (ha.2 d h.two 2 one_lt_two)
  refine ⟨⟨c,hc⟩,fun G he => hc.obstructs G ?_ he⟩
  have hh : G.multiplier = rot a :=
    (he.deriv_eq).trans ((P.hasDerivAt 0).deriv.trans h.tangent)
  rw [hh]
  exact ha.1

end
end ANNS.ChapterIII.SmallCycles
