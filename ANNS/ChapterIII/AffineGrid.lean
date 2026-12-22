module

public import ANNS.ChapterIII.AffinePanels
public import ANNS.ChapterIII.PanelFiniteness

/-! # A locally finite grid bounding all sign cells -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Walls

variable {A : Walls E J} {x y z : E} {i j : J} {p q : A.Label}

variable {s t : Finset A.Label} {w z : A.Label → ℝ}


open Metric PanelGluing

variable {I : Type} {n : ℕ}

def both (f : J → E →L[ℝ] ℝ) (b : J → ℝ) : Walls E (J ⊕ J) where
  linear := Sum.elim f (-f)
  bias := Sum.elim b (-b)
  opposite := by
    rintro (i|i)
    · exact ⟨Sum.inr i,fun x => by simp [add_comm]⟩
    exact ⟨Sum.inl i,fun x => by simp [add_comm]⟩

def combine (A : Walls E J) (B : Walls E I) : Walls E (J ⊕ I) where
  linear := Sum.elim A.linear B.linear
  bias := Sum.elim A.bias B.bias
  opposite := by
    rintro (i|i)
    · obtain ⟨j,hj⟩ := A.opposite i
      exact ⟨Sum.inl j,hj⟩
    obtain ⟨j,hj⟩ := B.opposite i
    exact ⟨Sum.inr j,hj⟩

theorem both_finite {f : J → E →L[ℝ] ℝ} {b : J → ℝ}
    (h : LocallyFinite (fun i => {x | f i x + b i = 0})) :
    LocallyFinite (both f b).wall := by
  apply (finite_range_sum h h).subset
  rintro (i|i)
  · exact Subset.rfl
  intro x hx
  change -f i x + -b i = 0 at hx
  change f i x + b i = 0
  linarith

theorem combine_finite {B : Walls E I} (ha : LocallyFinite A.wall) (hb : LocallyFinite B.wall) :
    LocallyFinite (combine A B).wall := by
  apply (finite_range_sum ha hb).subset
  rintro (i|i) <;> exact Subset.rfl

variable (e : E ≃L[ℝ] (Fin n → ℝ))

abbrev Lines (n : ℕ) := Fin n × ℤ

def grid : Walls E (Lines n ⊕ Lines n) :=
  both (fun a => (ContinuousLinearMap.proj a.1).comp e.toContinuousLinearMap)
    (fun a => -(a.2 : ℝ))

theorem grid_finite : LocallyFinite (grid e).wall := by
  apply both_finite
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt (‖e x‖ + 1)
  have hh : {y | ‖e y‖ < (N : ℝ)} ∈ 𝓝 x :=
    (isOpen_lt e.continuous.norm continuous_const).mem_nhds
      ((lt_add_one _).trans hN)
  refine ⟨_,hh,((finite_univ (α := Fin n)).prod (finite_Icc (-(N : ℤ)) (N : ℤ))).subset ?_⟩
  rintro ⟨i,k⟩ ⟨y,hy,hb⟩
  change e y i + -(k : ℝ) = 0 at hy
  have he : |(k : ℝ)| ≤ (N : ℝ) := by
    rw [← (sub_eq_zero.mp (show e y i - k = 0 from hy)),← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (le_of_lt hb)
  exact ⟨mem_univ _,abs_le.mp (by exact_mod_cast he : |k| ≤ (N : ℤ))⟩

theorem grid_bounded (x : E) : IsCompact ((grid e).cell ((grid e).code x)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖e x‖
  refine ((isCompact_closedBall (0 : Fin n → ℝ) (N : ℝ)).image e.symm.continuous).of_isClosed_subset
    (closed_cell _) ?_
  intro y hy
  refine ⟨e y,?_,e.symm_apply_apply _⟩
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)]
  intro i
  have hx : |e x i| ≤ (N : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans hN.le
  rw [Real.norm_eq_abs,abs_le]
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  constructor
  · have hh : Sum.inr (i,-(N : ℤ)) ∉ ((grid e).code x).val := by
      change ¬ 0 < -(e x i) + -(-((-(N : ℤ) : ℤ) : ℝ))
      push_cast
      linarith
    have hb := outside hy hh
    change -(e y i) + -(-((-(N : ℤ) : ℤ) : ℝ)) ≤ 0 at hb
    push_cast at hb
    linarith
  have hh : Sum.inl (i,(N : ℤ)) ∉ ((grid e).code x).val := by
    change ¬ 0 < e x i + -((N : ℤ) : ℝ)
    push_cast
    linarith
  have hb := outside hy hh
  change e y i + -((N : ℤ) : ℝ) ≤ 0 at hb
  push_cast at hb
  linarith

theorem grid_regular (h : LocallyFinite A.wall) : (combine A (grid e)).Regular := by
  refine ⟨local_cells (combine_finite h (grid_finite e)),?_⟩
  intro q
  refine (grid_bounded e (center q)).of_isClosed_subset (closed_cell _) ?_
  intro y hy i hi
  have hm : Sum.inr i ∈ q.val := hy (show Sum.inr i ∈ ((combine A (grid e)).code y).val from hi)
  exact (positive_center q).mpr hm

end Walls
end ANNS.ChapterIII.Triangulations
