import ANNS.ChapterI.ComplexPositiveTests

/-! ANNS I.9.6 on an arbitrary open set Ω. -/
open ANNS.OneVariable TopologicalSpace MeasureTheory

variable {Ω : Opens ℂ} {v : ℂ → ℝ}

example (hv : LocallyIntegrableOn v Ω) :
    (∃ u,Represents Ω v u) ↔ SemiPositive Ω v := mini_exercise_9_6 hv

example (hv : LocallyIntegrableOn v Ω) (h : SemiPositive Ω v) :
    ∃! w : Ω → WithBot ℝ,∃ u,Represents Ω v u ∧ w = fun x : Ω ↦ u (x:ℂ) :=
  mini_exercise_9_6_existsUnique hv h

example (hv : LocallyIntegrableOn v Ω) (h : SemiPositive Ω v) :
    SubharmonicOn (Radial.precise Ω v) Ω :=
  (Radial.representative hv h).1

example (hv : LocallyIntegrableOn v Ω) {u : ℂ → WithBot ℝ} (hu : Represents Ω v u)
    (φ : RealTest Ω) (hφ : ∀ z,0 ≤ φ z) : 0 ≤ (iDDbar Ω v (complexTest φ)).re :=
  Radial.positive hv hu φ hφ

open scoped ComplexOrder
example {f : ℂ → ℂ} (hf : LocallyIntegrableOn f Ω)
    (hr : ∀ᵐ z ∂volume.restrict Ω,(f z).im = 0) :
    (∃! w : Ω → WithBot ℝ,∃ u,Represents Ω (fun z ↦ (f z).re) u ∧ w = fun x : Ω ↦ u (x:ℂ)) ↔
      ∀ φ : Test Ω,(∀ z,0 ≤ φ z) → 0 ≤ complexIDDbar Ω f φ :=
  mini_exercise_9_6_complex hf hr
