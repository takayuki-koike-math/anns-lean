module

public import ANNSUedaBridge.CircleBrjunoStep

/-! # ANNS III.3.11. The starting index depends only on the width and the rotation number. -/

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
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

def width (θ t : ℝ) (i : ℕ) := 36*t + 4*reserve θ i
def movement (θ t : ℝ) (i : ℕ) := t - reserve θ i
def variation (θ : ℝ) (i : ℕ) := 1/4 - reserve θ i

structure Room (θ t : ℝ) (i : ℕ) : Prop where
  irr : Irrational θ
  arith : IsBrjuno θ
  pos : 0 < t
  amount : reserve θ i ≤ t
  deriv : reserve θ i ≤ 1/4

theorem start_index (h : Irrational θ) (b : IsBrjuno θ) (p : 0 < t) :
    ∃ i, Room θ t i := by
  obtain ⟨i,hi⟩ := ((reserve_vanish h b).2.eventually
    (gt_mem_nhds (lt_min p (by norm_num : (0:ℝ) < 1/4)))).exists
  exact ⟨i,h,b,p,hi.le.trans (min_le_left _ _),hi.le.trans (min_le_right _ _)⟩

theorem Room.later (h : Room θ t i) (l : i ≤ j) : Room θ t j :=
  ⟨h.irr,h.arith,h.pos,(reserve_mono h.irr h.arith l).trans h.amount,
    (reserve_mono h.irr h.arith l).trans h.deriv⟩

theorem Room.radius (h : Room θ t i) :
    0 < width θ t i ∧ width θ t i ≤ 48*t := by
  unfold width
  constructor <;> linarith [h.pos,h.amount,reserve_nonneg θ i]

theorem narrow (θ t : ℝ) (i : ℕ) : band (36*t) ⊆ band (width θ t i) :=
  band_mono (by unfold width; linarith [reserve_nonneg θ i])

theorem tol_small (i : ℕ) : wt (level i) 64 ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (by linarith [level_pos i])

theorem tol_vanish (i : ℕ) : Tendsto (fun n => wt (level (i+n)) 64) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => i+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id
  have b : Tendsto level atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simpa only [wt,comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((b.comp a).const_mul_atTop (by norm_num : (0:ℝ) < 64))

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
