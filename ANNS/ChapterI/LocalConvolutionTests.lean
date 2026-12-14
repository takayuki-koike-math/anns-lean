module

public import ANNS.ChapterI.LocalWeakDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Compact translated tests for locally integrable convolution

The test y -> theta(x-y) is an actual compact smooth Schwartz function.
Its real directional derivative, and hence d-bar, has the required minus
sign. These tests allow local weak derivatives of periodic data to be used
without assuming global Euclidean L2 integrability.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory LineDeriv
open scoped SchwartzMap ContDiff

namespace ANNS.LocalConvolution
open WeakWirtinger

def test {n : ℕ} {θ : Space n → ℂ} (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (x : Space n) : 𝓢(Space n,ℂ) :=
  (hs.comp_homeomorph (Homeomorph.subLeft x)).toSchwartzMap
    (hc.comp (contDiff_const.sub contDiff_id))

theorem test_apply {n : ℕ} {θ : Space n → ℂ} (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (x y : Space n) : test hc hs x y=θ (x-y) := rfl

theorem test_compact {n : ℕ} {θ : Space n → ℂ} (hc : ContDiff ℝ ∞ θ)
    (hs : HasCompactSupport θ) (x : Space n) : HasCompactSupport (test hc hs x : Space n → ℂ) :=
  hs.comp_homeomorph (Homeomorph.subLeft x)

theorem test_derivative {n : ℕ} {θ : Space n → ℂ} (hc : ContDiff ℝ ∞ θ)
    (hs : HasCompactSupport θ) (x y v : Space n) :
    lineDerivOp v (test hc hs x) y= -fderiv ℝ θ (x-y) v := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h := (hc.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ (fun z ↦ θ (x-z)) y v=_
  simpa [Function.comp_def] using congrArg (fun L : Space n →L[ℝ] ℂ ↦ L v) h.fderiv

def dbar {n : ℕ} (j : Fin n) (f : Space n → ℂ) (x : Space n) : ℂ :=
  (1/2 : ℂ)*(fderiv ℝ f x (realDirection j)+Complex.I*fderiv ℝ f x (imagDirection j))

theorem test_dbar {n : ℕ} {θ : Space n → ℂ} (hc : ContDiff ℝ ∞ θ)
    (hs : HasCompactSupport θ) (x y : Space n) (j : Fin n) :
    WirtingerEnergy.dbar j (test hc hs x) y= -dbar j θ (x-y) := by
  simp only [WirtingerEnergy.dbar,smul_apply,add_apply,test_derivative,smul_eq_mul,dbar]
  ring

theorem weak_test {n : ℕ} {θ f g : Space n → ℂ} (hc : ContDiff ℝ ∞ θ)
    (hs : HasCompactSupport θ) (j : Fin n)
    (hw : LocalWeakWirtinger.HasDbarOn univ f g j) (x : Space n) :
    (∫ y,θ (x-y)*g y)=∫ y,dbar j θ (x-y)*f y := by
  have h := hw (test hc hs x) (test_compact hc hs x) (subset_univ _)
  simp only [test_apply,test_dbar,smul_eq_mul,neg_mul,integral_neg,neg_neg] at h
  exact h

end ANNS.LocalConvolution
