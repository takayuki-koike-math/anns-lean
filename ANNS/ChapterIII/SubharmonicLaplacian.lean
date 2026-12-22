module

public import ANNS.ChapterIII.LaplacianPerturbation

/-! # ANNS III.2.81. The classical C² one-variable subharmonicity criterion used in III.2.81. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Plane

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open InnerProductSpace
open scoped Laplacian

variable {U : Set ℂ} {f g : ℂ → ℝ} {x z : ℂ} {r ε : ℝ}

def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem perturb_anti (f : ℂ → ℝ) (z : ℂ) :
    Antitone fun n ↦ ofReal (perturb f (eps n)) z := by
  intro n m h
  apply WithBot.coe_le_coe.mpr
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)) (sq_nonneg ‖z‖)

theorem perturb_inf (f : ℂ → ℝ) :
    (fun z ↦ ⨅ n : ℕ, ofReal (perturb f (eps n)) z) = ofReal f := by
  funext z
  apply le_antisymm
  · by_contra! h
    obtain ⟨t,ht⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h)
    rw [← ht] at h
    have hh : ∀ n, t ≤ f z + eps n * ‖z‖^2 := by
      intro n
      apply WithBot.coe_le_coe.mp
      rw [ht]
      exact ciInf_le (OrderBot.bddBelow _) n
    have he : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hl := ge_of_tendsto (tendsto_const_nhds (x := f z) |>.add (he.mul_const (‖z‖^2)))
      (Eventually.of_forall hh)
    simp only [zero_mul,add_zero] at hl
    exact (WithBot.coe_lt_coe.mp h).not_ge hl
  apply le_ciInf
  intro n
  exact WithBot.coe_le_coe.mpr (le_add_of_nonneg_right
    (mul_nonneg (eps_pos n).le (sq_nonneg ‖z‖)))

theorem criterion (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    SubharmonicOn (ofReal f) U ↔ ∀ z ∈ U, 0 ≤ Δ f z := by
  refine ⟨fun hu _ hz ↦ laplacian_nonneg ho hf hu hz,fun h ↦ ?_⟩
  rw [← perturb_inf]
  exact Slice.decreasing ho (fun n ↦ perturb_subharmonic ho hf h (eps_pos n))
    (fun z _ ↦ perturb_anti f z)

end ANNS.ChapterIII.Plurisubharmonic.Plane
