module

public import ANNS.ChapterIII.QuadraticModel
public import ANNS.ChapterIII.FrameSpectrum

/-! # ANNS III.1, pp.374–375. Positive index of a Hermitian form by projection -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Sylvester

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Hypersurface

variable {n m : ℕ} {r : Fin n → ℝ} {s : Fin m → ℝ} {A : Mat n} {B : Mat m}

abbrev Pos (r : Fin n → ℝ) := {i : Fin n // 0 < r i}
abbrev data (r : Fin n → ℝ) := Pos r → ℂ

def inc (r : Fin n → ℝ) : data r →ₗ[ℂ] H n where
  toFun u i := if h : 0 < r i then u ⟨i,h⟩ else 0
  map_add' u v := by ext i; by_cases hi : 0 < r i <;> simp [hi]
  map_smul' a v := by ext i; by_cases hi : 0 < r i <;> simp [hi]

def proj (r : Fin n → ℝ) : H n →ₗ[ℂ] data r where
  toFun v i := v i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem inc_pos (u : data r) (i : Pos r) : inc r u i.val = u i := by
  simp [inc,i.property]

theorem inc_zero (u : data r) (i : Fin n) (hi : ¬ 0 < r i) : inc r u i = 0 := by
  simp [inc,hi]

def energy (r : Fin n → ℝ) (u : H n) : ℝ := ∑ i, r i * ‖u i‖ ^ 2

theorem diagonal_energy (r : Fin n → ℝ) (u : H n) :
    (energy r u : ℂ) = OneOne.h (diagonal fun i ↦ (r i : ℂ)) u u :=
  model_diag r (u,0)

theorem energy_positive {u : data r} (hu : u ≠ 0) : 0 < energy r (inc r u) := by
  apply Finset.sum_pos'
  · intro i _
    by_cases hi : 0 < r i
    · exact mul_nonneg hi.le (sq_nonneg _)
    · rw [inc_zero u _ hi,norm_zero]
      simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    exact ⟨i.val,Finset.mem_univ _, by
      rw [inc_pos]; exact mul_pos i.property (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩

theorem energy_nonpos {u : H n} (hu : proj r u = 0) : energy r u ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : 0 < r i
  · have he : u i = 0 := congrFun hu ⟨i,hi⟩
    simp [he]
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)

theorem pos_mono (L : H n →ₗ[ℂ] H m) (he : ∀ u, energy s (L u) = energy r u) :
    Fintype.card (Pos r) ≤ Fintype.card (Pos s) := by
  let P := (proj s).comp (L.comp (inc r))
  have hP : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro u hu
    by_contra hn
    have h : energy s (L (inc r u)) ≤ 0 := energy_nonpos hu
    rw [he] at h
    exact h.not_gt (energy_positive hn)
  simpa [data,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hP

end ANNS.ChapterIII.Sylvester
