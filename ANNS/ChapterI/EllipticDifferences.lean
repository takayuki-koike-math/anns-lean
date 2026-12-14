module

public import ANNS.ChapterI.EllipticMovingCarriers

/-! # Iterated coordinate difference quotients with a common mesh

All steps of a fixed word use h = 1/(t+1). Coefficients and test
functions may themselves depend on t.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

variable {n : ℕ} {K L U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}

def delta (i : Fin n) (F : ℕ → Chart n → ℂ) (t : ℕ) (x : Chart n) : ℂ :=
  (stepSize t : ℂ)⁻¹ * (moves i F t x - F t x)

def quotients : List (Fin n) → (ℕ → Chart n → ℂ) → ℕ → Chart n → ℂ
  | [], F => F
  | i::w, F => delta i (quotients w F)

theorem quotients_append (w z : List (Fin n)) (F : ℕ → Chart n → ℂ) :
    quotients (w++z) F = quotients w (quotients z F) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.cons_append,quotients,ih,quotients]

theorem quotients_add (w : List (Fin n)) (F G : ℕ → Chart n → ℂ) :
    quotients w (fun t x ↦ F t x + G t x) =
      fun t x ↦ quotients w F t x + quotients w G t x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext t x
    simp only [quotients,ih,delta,moves]
    ring

theorem quotients_sub (w : List (Fin n)) (F G : ℕ → Chart n → ℂ) :
    quotients w (fun t x ↦ F t x - G t x) =
      fun t x ↦ quotients w F t x - quotients w G t x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext t x
    simp only [quotients,ih,delta,moves]
    ring

theorem quotients_sum (w : List (Fin n)) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → Chart n → ℂ) :
    quotients w (fun t x ↦ ∑ j ∈ s, f j t x) =
      fun t x ↦ ∑ j ∈ s,quotients w (f j) t x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext t x
    simp only [quotients,ih,delta,moves,← Finset.sum_sub_distrib,Finset.mul_sum]

theorem quotients_scale (w : List (Fin n)) (σ : ℕ → ℂ) (F : ℕ → Chart n → ℂ) :
    quotients w (fun t x ↦ σ t * F t x) = fun t x ↦ σ t * quotients w F t x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext t x
    simp only [quotients,ih,delta,moves]
    ring

theorem quotients_moves (w : List (Fin n)) (i : Fin n) (F : ℕ → Chart n → ℂ) :
    quotients w (moves i F) = moves i (quotients w F) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext t x
    rw [quotients,ih]
    simp only [quotients,delta,moves,add_left_comm]

theorem delta_mul (i : Fin n) (F G : ℕ → Chart n → ℂ) :
    delta i (fun t x ↦ F t x * G t x) =
      fun t x ↦ F t x * delta i G t x + delta i F t x * moves i G t x := by
  funext t x
  simp only [delta,moves]
  ring

theorem quotients_smooth (hF : ∀ t,ContDiff ℝ ∞ (F t)) (w : List (Fin n)) :
    ∀ t,ContDiff ℝ ∞ (quotients w F t) := by
  induction w with
  | nil => exact hF
  | cons i w ih =>
    intro t
    exact contDiff_const.mul (((ih t).comp (contDiff_const.add contDiff_id)).sub (ih t))

end ANNS.EllipticLocal
