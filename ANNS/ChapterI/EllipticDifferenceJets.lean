module

public import ANNS.ChapterI.EllipticDifferences

/-! # Directional derivatives commute with every forward difference word

The statement is pointwise for smooth functions. This allows all
estimates to be applied before passage to the weak limit.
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

theorem diff_smooth_global (w : List (Fin n)) {f : Chart n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (diff w f) :=
  contDiffOn_univ.mp (diff_smooth isOpen_univ hf.contDiffOn w)

theorem derivative_delta (i j : Fin n) (hF : ∀ t,ContDiff ℝ ∞ (F t)) (t : ℕ) :
    diff [i] (delta j F t) = delta j (fun s ↦ diff [i] (F s)) t := by
  have hf := (hF t).differentiable (by simp)
  let f := fun x ↦ F t (stepVector j t + x)
  have hg : Differentiable ℝ f := hf.comp (show Differentiable ℝ (fun x ↦ stepVector j t + x) by fun_prop)
  funext x
  change fderiv ℝ ((stepSize t : ℂ)⁻¹ • (f - F t)) x (Pi.basisFun ℝ (Fin n) i) = _
  rw [fderiv_const_smul ((hg x).sub (hf x)),fderiv_sub (hg x) (hf x)]
  unfold f
  rw [fderiv_comp_add_left]
  rfl

theorem derivative_quotients (i : Fin n) (w : List (Fin n)) (hF : ∀ t,ContDiff ℝ ∞ (F t)) :
    (fun t ↦ diff [i] (quotients w F t)) = quotients w (fun t ↦ diff [i] (F t)) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext t
    rw [quotients,derivative_delta i j (quotients_smooth hF w),ih]
    rfl

theorem diff_quotients (z w : List (Fin n)) (hF : ∀ t,ContDiff ℝ ∞ (F t)) :
    (fun t ↦ diff z (quotients w F t)) = quotients w (fun t ↦ diff z (F t)) := by
  induction z with
  | nil => rfl
  | cons i z ih =>
    have h := derivative_quotients (F := fun t ↦ diff z (F t)) i w
      (fun t ↦ diff_smooth_global _ (hF t))
    rw [← ih] at h
    exact h

end ANNS.EllipticLocal
