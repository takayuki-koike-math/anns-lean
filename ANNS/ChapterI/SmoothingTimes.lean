module

public import ANNS.ChapterI.SmoothingGraph

/-! # I.8.12. Concatenating a sequence of homotopies without moving the earlier time slots. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

def clock (n : ℕ) : ℝ := 1 - (1/2 : ℝ)^n

theorem clock_step (n : ℕ) : clock n < clock (n+1) := by
  rw [clock,clock,pow_succ]
  have hp : 0 < (1/2 : ℝ)^n := by positivity
  linarith

theorem clock_lt_one (n : ℕ) : clock n < 1 := sub_lt_self _ (by positivity)

theorem clock_nonneg (n : ℕ) : 0 ≤ clock n := by
  induction n with
  | zero => simp [clock]
  | succ n ih => exact ih.trans (clock_step n).le

def slot (n : ℕ) (t : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (((t:ℝ)-clock n)/(clock (n+1)-clock n))),
    le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem slot_continuous (n : ℕ) : Continuous (slot n) := by
  unfold slot
  fun_prop (disch := exact (sub_pos.mpr (clock_step n)).ne')

theorem slot_zero (n : ℕ) {t : unitInterval} (h : (t:ℝ)=clock n) : slot n t=0 := by
  apply Subtype.ext
  simp [slot,h]

theorem slot_one (n : ℕ) {t : unitInterval} (h : clock (n+1) ≤ (t:ℝ)) : slot n t=1 := by
  have hu : 1 ≤ ((t:ℝ)-clock n)/(clock (n+1)-clock n) := by
    rw [le_div_iff₀ (sub_pos.mpr (clock_step n)),one_mul]
    exact sub_le_sub_right h _
  apply Subtype.ext
  simp [slot,min_eq_left hu]

variable (n : ℕ) (H D : unitInterval × M → N)

def join (z : unitInterval × M) : N :=
  if (z.1:ℝ) ≤ clock n then H z else D (slot n z.1,z.2)

def Stationary : Prop := ∀ t : unitInterval, clock n ≤ (t : ℝ) → ∀ x : M,H (t,x)=H (1,x)

theorem join_continuous (hh : Continuous H) (hd : Continuous D)
    (hst : Stationary n H) (he : ∀ x,D (0,x)=H (1,x)) : Continuous (join n H D) := by
  refine continuous_if_le (continuous_subtypeVal.comp continuous_fst) continuous_const
    hh.continuousOn (hd.comp (((slot_continuous n).comp continuous_fst).prodMk continuous_snd)).continuousOn ?_
  rintro ⟨t,x⟩ h
  change (t:ℝ)=clock n at h
  change H (t,x)=D (slot n t,x)
  rw [slot_zero n h,he,hst t h.ge]

omit [TopologicalSpace M] [TopologicalSpace N]

theorem join_end {t : unitInterval} (ht : clock (n+1) ≤ (t : ℝ)) (x : M) :
    join n H D (t,x)=D (1,x) := by
  simp only [join,ite_eq_right (not_le.mpr ((clock_step n).trans_le ht)),slot_one n ht]

theorem join_off (hst : Stationary n H) (x : M) (hx : ∀ t,D (t,x)=H (1,x)) (t : unitInterval) :
    join n H D (t,x)=H (t,x) := by
  unfold join
  split
  · rfl
  · rename_i h
    exact (hx _).trans (hst t (le_of_not_ge h) x).symm

end ANNS.RelativeSmoothing
