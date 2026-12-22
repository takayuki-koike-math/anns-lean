module

public import ANNS.ChapterIII.KazamaArithmetic
public import ANNS.ChapterI.LiouvilleNumbers

/-! # ANNS III.2.202. Asymptotically zero angles form a residual subset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

open Set Filter Function Metric ANNS
open scoped Topology Real
variable {u z : ℂ} {θ : ℝ} {n : ℕ}

def AsymptoticallyZero (θ : ℝ) : Prop := Irrational θ ∧ ¬ Bound (phase θ)

theorem intDist_at_rat (q : ℚ) : intDist (q.den * (q:ℝ)) = 0 := by
  have e : (q.den:ℝ)*(q:ℝ) = (q.num:ℝ) := by
    rw [Rat.cast_def]
    exact mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)
  refine le_antisymm ?_ (show 0 ≤ intDist (q.den * (q:ℝ)) from infDist_nonneg)
  rw [e,intDist_eq]
  exact le_trans (round_le _ q.num) (by rw [sub_self,abs_zero])

def smallDistances (k : ℕ) : Set ℝ :=
  ⋃ n : ℕ, {x : ℝ | intDist ((↑n+1) * x) < 1 / (k+1:ℝ) * Real.exp (-↑k * (↑n+1))}

theorem smallDistances_open (k : ℕ) : IsOpen (smallDistances k) := by
  refine isOpen_iUnion fun n => isOpen_lt ?_ continuous_const
  unfold intDist
  exact (continuous_infDist_pt _).comp (continuous_const.mul continuous_id)

theorem smallDistances_dense (k : ℕ) : Dense (smallDistances k) := by
  refine Dense.mono (s₁:=range (Rat.cast : ℚ → ℝ)) (range_subset_iff.mpr fun q => ?_) Rat.denseRange_cast
  refine mem_iUnion.mpr ⟨q.den-1,?_⟩
  simp only [mem_ofPred_eq]
  rw [← Nat.cast_succ,show (q.den-1).succ = q.den from Nat.sub_add_cancel q.den_pos,intDist_at_rat]
  positivity

theorem not_positive_of_smallDistances (h : ∀ k, θ ∈ smallDistances k) : ¬ AsymptoticallyPositive θ := by
  rintro ⟨C,b,hc,_,d⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (max b (1/C))
  have j := le_of_lt ((le_max_left _ _).trans_lt hk)
  have m : 1 / (↑k + 1 : ℝ) ≤ C := by
    have r := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hk)
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨n,p⟩ := mem_iUnion.mp (h k)
  simp only [mem_ofPred_eq] at p
  have y := d (n+1) (Nat.succ_pos _)
  rw [Nat.cast_succ] at y
  exact (not_lt.mpr ((mul_le_mul m (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg j) (by positivity))) (Real.exp_pos _).le hc.le).trans y)) p

theorem residual_zero : ∀ᶠ θ in residual ℝ, AsymptoticallyZero θ := by
  have t : ∀ᶠ θ in residual ℝ, ∀ k : ℕ, θ ∈ smallDistances k :=
    eventually_countable_forall.mpr fun k =>
      residual_of_dense_open (smallDistances_open k) (smallDistances_dense k)
  filter_upwards [eventually_residual_liouville,t] with x hx ht
  exact ⟨hx.irrational,fun d => not_positive_of_smallDistances ht ((bound_phase_iff _).mp d)⟩

theorem dense_zero : Dense {θ | AsymptoticallyZero θ} := dense_of_mem_residual residual_zero

end ANNS.ChapterIII.Kazama

