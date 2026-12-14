module

import ANNS.ChapterI.CircleFourierRegularity
import ANNS.ChapterI.CircleSmoothFourierNorm

/-! The circle Fourier model has genuine compact inclusions and C^l
representatives. The last formula uses actual derivatives and the ANNS
unnormalized integral, rather than an assumed spectral identity. -/

noncomputable section
open Function MeasureTheory
open scoped ContDiff
open ANNS.CircleSobolev

example : IsCompactOperator (lower (show 1 ≤ 3 by omega)) :=
  lower_compact (show 1 < 3 by omega)

example (u : Space 3) : ContDiff ℝ (1 : ℕ) (thetaDerivative (show 0 < 3 by omega) u) :=
  thetaRepresentative_contDiff (show 1 < 3 by omega) u

example (u : Space 3) :
    deriv (thetaDerivative (show 0 < 3 by omega) u)=thetaDerivative (show 1 < 3 by omega) u := by
  funext x
  exact (thetaDerivative_hasDeriv (show 0+1 < 3 by omega) u x).deriv

example (k : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hp : Periodic f (2*Real.pi)) :
    (annsNorm k (smoothPeriodicToSpace k f hf hp))^2=
      ∑ m ∈ Finset.range (k+1),∫ x in 0..2*Real.pi,‖iteratedDeriv m f x‖^2 :=
  smoothPeriodicToSpace_annsNorm_sq k f hf hp
