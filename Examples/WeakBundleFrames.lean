import ANNS.ChapterI.BundleWeakFrameChange
import ANNS.ChapterI.LocalConnectionGauge

/-! Weak connection data transform under an actual local smooth matrix.
The bundle adapter below is also checked through the public import.
-/

noncomputable section
open Set MeasureTheory ANNS ANNS.WeakWirtinger ANNS.LocalCovariantDbar
open scoped ContDiff

example {Ω : Set (Space 2)} (hΩ : IsOpen Ω)
    (A Γ Λ : Space 2 → Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ A x a b) Ω)
    (hΓ : ∀ a b,ContinuousOn (fun x ↦ Γ x a b) Ω)
    (f h : Fin 3 → Space 2 → ℂ) (hf : ∀ a,LocalLp.On (f a) 2 volume Ω)
    (hh : ∀ a,LocalLp.On (h a) 2 volume Ω) (j : Fin 2)
    (hchange : ∀ x ∈ Ω,coefficientDbar j A x+Λ x*A x=A x*Γ x)
    (hw : HasDerivativeOn Ω Γ f h j) :
    HasDerivativeOn Ω Λ (coefficientTerm A f) (coefficientTerm A h) j :=
  weak_connection_frame_change hΩ A Γ Λ hA hΓ f h hf hh j hchange hw

#check SmoothBundle.CoordinateCover.mixed_weak_connection_change
#check LocalCovariantDbar.transformed_exists_h1_on
