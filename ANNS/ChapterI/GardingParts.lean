module

public import ANNS.ChapterI.GardingPlancherel
public import ANNS.ChapterI.CompactBilinearAdjoint
public import ANNS.ChapterI.EllipticDualLimits
public import ANNS.ChapterI.EllipticDifferenceExtension

/-! # Integration by parts for real derivative words on complex test functions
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

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}


theorem testPair_shift (i : Fin n) {f g : Chart n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport f) :
    testPair f (diff [i] g) = -testPair (diff [i] f) g := by
  let B := ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap).flip
  have h := CompactBilinearAdjoint.directional_adjoint volume B hg hf hs
    (Pi.basisFun ℝ (Fin n) i)
  simp only [map_neg,integral_neg] at h
  exact h

theorem testPair_word (w : List (Fin n)) {f g : Chart n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport f) :
    testPair f (diff w g) = (-1 : ℂ)^w.length * testPair (diff w.reverse f) g := by
  induction w generalizing f with
  | nil => simp [diff_nil]
  | cons i w ih =>
    have h₁ := diff_smooth_global [i] hf
    have h₂ : HasCompactSupport (diff [i] f) :=
      hs.of_isClosed_subset (isClosed_tsupport _) (diff_support [i] f)
    change testPair f (diff [i] (diff w g)) = _
    rw [testPair_shift i hf (diff_smooth_global w hg) hs,ih h₁ h₂,List.reverse_cons,
      diff_append,List.length_cons,pow_succ]
    ring

theorem testPair_flip (f g : Chart n → ℂ) : conj (testPair f g) = testPair g f := by
  rw [testPair,testPair,← integral_conj]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

end ANNS.EllipticLocal
