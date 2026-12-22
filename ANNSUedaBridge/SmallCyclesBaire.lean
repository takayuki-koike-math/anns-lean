module

public import ANNSUedaBridge.SmallCyclesTorsion

/-! # ANNS III.3.14–15, IV.7.4. Proposition III.3.15 on ℝ/ℤ. -/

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

theorem continuous_bound (d n : ℕ) : Continuous (fun a => bound d (rot a) n) :=
  (Real.continuous_rpow_const (by positivity)).comp
    ((continuous_const.sub (rot_cont.pow n)).norm)

theorem one_step (hd : 2 ≤ d) (A : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in residual Angles, ∃ n, N < n ∧ A^n * bound d (rot a) n < ε := by
  apply residual_of_dense_open
  · apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨n,hn,h⟩
    have ht : Continuous (fun a => A^n * bound d (rot a) n) :=
      continuous_const.mul (continuous_bound d n)
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds h)] with b hb
    exact ⟨n,hn,hb⟩
  apply Dense.mono _ rational_dense
  intro a ha
  obtain ⟨n,h₁,h₂⟩ := rational_index ha N
  have hp : 1 < d^n := one_lt_pow₀ (by omega) (by omega)
  have hn : ((d^n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show d^n-1 ≠ 0 by omega)
  refine ⟨n,h₁,?_⟩
  rwa [bound,h₂,sub_self,norm_zero,Real.zero_rpow (inv_ne_zero hn),mul_zero]

theorem cremer_residual (hd : 2 ≤ d) (A : ℝ) :
    ∀ᶠ a in residual Angles, Cremer d A (rot a) := by
  have hs : ∀ᶠ a in residual Angles, ∀ j N : ℕ, ∃ n, N < n ∧
      A^n * bound d (rot a) n < 1/((j:ℝ)+1) :=
    eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr
      fun N => one_step hd A N (by positivity)
  filter_upwards [hs] with a ha
  refine cremer_iff.mpr (fun ε hε => frequently_atTop.mpr fun N => ?_)
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨n,hn,he⟩ := ha j N
  exact ⟨n,hn.le,he.trans hj⟩

def parameters (d : ℕ) (A : ℝ) : Set Angles :=
  {a | Aperiodic (rot a) ∧ Cremer d A (rot a)}

theorem proposition_3_15 (hd : 2 ≤ d) (_ha : 1 < A) :
    parameters d A ∈ residual Angles ∧ Dense (parameters d A) ∧
      ¬(parameters d A).Countable := by
  have h : parameters d A ∈ residual Angles :=
    aperiodic_residual.and (cremer_residual hd A)
  exact ⟨h,dense_of_mem_residual h,residual_uncountable h⟩

end
end ANNS.ChapterIII.SmallCycles
