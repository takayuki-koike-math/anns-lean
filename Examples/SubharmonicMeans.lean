import ANNS.ChapterI.SubmeanSupremum
import ANNS.ChapterI.SubmeanUnique

/-! ANNS v1.2, I.9.4, I.9.6 and I.9.7. -/

open ANNS.OneVariable MeasureTheory Set Metric Filter Real

variable {U : Set ℂ} {u v : ℂ → WithBot ℝ} {z : ℂ} {R : ℝ}

example (hU : IsOpen U) (hc : IsPreconnected U) (hu : SubharmonicOn u U)
    (h : ∃ x ∈ U,u x ≠ ⊥) : LocallyIntegrableOn (realPart u) U :=
  (lemma_I_9_4 hU hc hu h).1

example (hu : SubharmonicOn u U) (hs : closedBall z R ⊆ U)
    (hz : u z ≠ ⊥) (hr : 0 < R) :
    realPart u z ≤ (π * R^2)⁻¹ * ∫ x in ball z R,realPart u x :=
  formula_57 hu hs hz hr

example (hu : SubharmonicOn u U) (hs : closedBall (0 : ℂ) R ⊆ U)
    (hz : z ∈ ball (0 : ℂ) R) (hf : u z ≠ ⊥) :
    CircleIntegrable (poissonKernel 0 z • realPart u) 0 R := (poisson_integral hu hs hz hf).2.1

example (hU : IsOpen U) (hu : SubharmonicOn u U) (hv : SubharmonicOn v U)
    (he : u =ᵐ[volume.restrict U] v) : EqOn u v U := mini_exercise_9_6_unique hU hu hv he

example {f : ℕ → ℂ → WithBot ℝ} {ρ r A B a : ℝ}
    (h : ∀ k,SubharmonicOn (f k) (ball 0 r)) (hρ : ρ < R) (hr : R < r)
    (hb : ∀ k,∀ x ∈ ball (0 : ℂ) R,f k x ≤ B)
    (hl : ∀ x ∈ ball (0 : ℂ) r,limsup (fun k ↦ f k x) atTop ≤ A) (ha : A < a) :
    ∃ N : ℕ,0 < N ∧ ∀ k > N,∀ x ∈ closedBall (0 : ℂ) ρ,f k x ≤ a :=
  mini_exercise_9_7_ii h hρ hr hb hl ha

example {ρ r : ℝ} (hu : SubharmonicOn u (ball 0 r)) (hne : ∃ x ∈ ball (0 : ℂ) r,u x ≠ ⊥)
    (hρ : ρ < R) (hr : R < r) (hz : z ∈ ball (0 : ℂ) ρ) :
    u z ≤ (↑(circleAverage (fun x : ℂ ↦ (R^2 - ‖z‖^2) / ‖x-z‖^2 * realPart u x) 0 R) :
      WithBot ℝ) :=
  (mini_exercise_9_7_integral hu hne hρ hr hz).2.2

example {f : ℕ+ → ℂ → WithBot ℝ} {A a ρ r : ℝ}
    (hu : ∀ k,SubharmonicOn (f k) (ball 0 r)) (h0 : 0 < ρ) (hρ : ρ < R) (hr : R < r)
    (hb : BddAbove (range fun k ↦ sSup (f k '' ball 0 R)))
    (hl : ∀ z ∈ ball (0 : ℂ) r,limsup (fun k ↦ f k z) atTop ≤ A) (ha : A < a) :
    ∃ N : ℕ+,∀ k > N,sSup (f k '' ball 0 ρ) ≤ (a : WithBot ℝ) :=
  mini_exercise_9_7_sup hu h0 hρ hr hb hl ha
