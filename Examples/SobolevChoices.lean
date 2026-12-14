module

import ANNS.ChapterI.SobolevChoiceEquivalence
import ANNS.ChapterI.LocalL2SobolevNorm

/-! Changing all auxiliary choices and comparing genuine measurable classes.
The last example is restricted to smooth classes: no unproved completeness
or density of the whole local L² quotient is used.
-/

noncomputable section
open Function Bundle MeasureTheory
open scoped ContDiff Manifold
open ANNS

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C D : SmoothBundle.CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (Q : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (D.chart j).source))

example (k : ℕ) (f : C.SobolevSpace P k) :
    D.sobolevChoiceEquiv C Q P k (C.sobolevChoiceEquiv D P Q k f)=f :=
  C.sobolevChange_left_inverse D P Q k f

example {k l : ℕ} (hkl : k ≤ l) (f : C.SobolevSpace P l) :
    D.sobolevLower Q hkl (C.sobolevChoiceEquiv D P Q l f)=
      C.sobolevChoiceEquiv D P Q k (C.sobolevLower P hkl f) :=
  congrArg (fun T ↦ T f) (C.sobolevChange_lower D P Q hkl)

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
example (s : C.locallyLpClasses volume 2) (h : C.localL2Norm volume P s=0) : s=0 :=
  (C.localL2Norm_eq_zero volume P s).mp h

example : ∃ c d : ℝ,0 < c ∧ 0 < d ∧ ∀ f : C.compatible,
    D.localL2Norm volume Q (D.smoothLocalL2Class volume (C.changeCover D f)) ≤
      c * C.localL2Norm volume P (C.smoothLocalL2Class volume f) ∧
    C.localL2Norm volume P (C.smoothLocalL2Class volume f) ≤
      d * D.localL2Norm volume Q (D.smoothLocalL2Class volume (C.changeCover D f)) := by
  simpa only [SmoothBundle.CoordinateCover.localL2Norm_smooth] using
    C.sobolev_norm_equivalent D P Q 0
