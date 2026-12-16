module

public import ANNS.ChapterII.SmoothCategory
public import ANNS.ChapterII.CrossingManifold
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # ANNS II.3.28 and Mini-Exercise II.3.29. A missing smooth equalizer -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

namespace Crossing

open SmoothMfd
open scoped ContDiff

abbrev line : SmoothMfd := ofSpace ℝ
abbrev plane : SmoothMfd := ofSpace (ℝ × ℝ)

def multiply : plane ⟶ line :=
  ⟨fun p : ℝ × ℝ ↦ p.1 * p.2, contMDiff_iff_contDiff.mpr (by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 * p.2)
    exact contDiff_fst.mul contDiff_snd)⟩

def origin : plane ⟶ line := constant plane (0 : ℝ)

def horizontal : line ⟶ plane :=
  ⟨fun t ↦ (t,0), contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)⟩

def vertical : line ⟶ plane :=
  ⟨fun t ↦ (0,t), contMDiff_iff_contDiff.mpr (contDiff_const.prodMk contDiff_id)⟩

theorem axis_x : horizontal ≫ multiply = horizontal ≫ origin :=
  SmoothMfd.ext fun t ↦ mul_zero (M₀ := ℝ) t

theorem axis_y : vertical ≫ multiply = vertical ≫ origin :=
  SmoothMfd.ext fun t ↦ zero_mul (M₀ := ℝ) t

/-- Cancellation tested on constant maps out of a nonempty smooth object. -/
theorem injective_of_mono {X Y : SmoothMfd.{0}} (e : X ⟶ Y) [Mono e] :
    Function.Injective (apply e) := by
  intro x y h
  have H : constant line (Y := X) x ≫ e = constant line (Y := X) y ≫ e :=
    SmoothMfd.ext fun _ ↦ h
  exact congrArg (fun f : line ⟶ X ↦ apply f (0 : ℝ)) ((cancel_mono e).mp H)

end Crossing

open SmoothMfd Crossing

theorem example_3_28_set (p : ℝ × ℝ) :
    apply multiply p = apply origin p ↔ p.1 = 0 ∨ p.2 = 0 := mul_eq_zero (a := p.1) (b := p.2)

/-- No equalizer even with the dimension and model of its source unspecified.
Appendix pp.875–876, with constant maps from the real line testing points. -/
theorem mini_exercise_3_29 : ¬ HasEqualizer multiply origin := by
  intro h
  let E := equalizer multiply origin
  let e : E ⟶ plane := equalizer.ι multiply origin
  let a : line ⟶ E := equalizer.lift horizontal axis_x
  let b : line ⟶ E := equalizer.lift vertical axis_y
  have hz (x : E.carrier) : (apply e x).1 * (apply e x).2 = (0 : ℝ) :=
    congrArg (fun f : E ⟶ line ↦ apply f x) (equalizer.condition multiply origin)
  have hx (t : ℝ) : apply e (apply a t) = (t,0) :=
    congrArg (fun f : line ⟶ plane ↦ apply f t) (equalizer.lift_ι horizontal axis_x)
  have hy (t : ℝ) : apply e (apply b t) = (0,t) :=
    congrArg (fun f : line ⟶ plane ↦ apply f t) (equalizer.lift_ι vertical axis_y)
  have h0 := injective_of_mono e ((hx 0).trans (hy 0).symm)
  exact no_smooth_lifts (E := E.model) (M := E.carrier)
    (smooth_apply e) hz (smooth_apply a) (smooth_apply b) h0 hx hy

theorem example_3_28 : ¬ HasLimit (parallelPair multiply origin) := mini_exercise_3_29

end ANNS.ChapterII
