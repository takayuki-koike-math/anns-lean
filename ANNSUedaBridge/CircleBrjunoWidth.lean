module

public import ANNSUedaBridge.CircleBrjunoMass

/-! # ANNS III.3.11. Summability of the strip-width losses under the original Brjuno condition. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}

def debit (θ : ℝ) (i : ℕ) : ℝ := 64 * (level i / cutoff θ i)

theorem debit_pos (θ : ℝ) (i : ℕ) : 0 < debit θ i :=
  mul_pos (by norm_num) (div_pos (level_pos _) (cutoff_pos _ _))

theorem debit_prod (θ : ℝ) (i : ℕ) : debit θ i * cutoff θ i = 64 * level i := by
  rw [debit,mul_assoc,div_mul_cancel₀ _ (cutoff_pos _ _).ne']

theorem debit_summable (h : Irrational θ) (hb : IsBrjuno θ) :
    Summable (debit θ) := by
  have u : Summable (fun i => level i / cutoff θ i) :=
    summable_of_sum_le (fun i => (div_pos (level_pos _) (cutoff_pos _ _)).le) (sum_div h hb)
  exact u.mul_left 64

def reserve (θ : ℝ) (i : ℕ) := ∑' n, debit θ (n+i)

theorem reserve_nonneg (θ : ℝ) (i : ℕ) : 0 ≤ reserve θ i :=
  tsum_nonneg (fun n => (debit_pos θ (n+i)).le)

theorem reserve_vanish (h : Irrational θ) (hb : IsBrjuno θ) :
    Summable (debit θ) ∧ Tendsto (reserve θ) atTop (𝓝 0) :=
  ⟨debit_summable h hb,tendsto_sum_nat_add (debit θ)⟩

theorem reserve_step (h : Irrational θ) (hb : IsBrjuno θ) (i : ℕ) :
    reserve θ i = debit θ i + reserve θ (i+1) := by
  have u := (summable_nat_add_iff i).mpr (debit_summable h hb)
  have w := u.tsum_eq_zero_add
  simpa only [reserve,zero_add,add_assoc,add_comm 1 i] using w

theorem reserve_mono (h : Irrational θ) (hb : IsBrjuno θ) : Antitone (reserve θ) := by
  apply antitone_nat_of_succ_le
  intro i
  exact (le_add_of_nonneg_left (debit_pos θ i).le).trans (reserve_step h hb i).ge

theorem debit_le_reserve (h : Irrational θ) (hb : IsBrjuno θ) (i : ℕ) :
    debit θ i ≤ reserve θ i := by
  rw [reserve_step h hb i]
  exact le_add_of_nonneg_right (reserve_nonneg _ _)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
