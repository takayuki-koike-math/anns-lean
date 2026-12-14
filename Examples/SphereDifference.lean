import ANNS.ChapterI.ConstantDifference
import ANNS.ChapterI.SmoothDifferenceKernel
import ANNS.ChapterI.LaurentUniqueness

open ANNS.AnnularCauchy ANNS.SphereDifference
open Metric

noncomputable section

variable {r R : ℝ} (hr : 0 < r) (h : r < R)
include hr h

example (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (annulus r R)) {z : ℂ} (hz : z ∈ annulus r R) :
    HasSum (fun k : ℤ ↦ coeff r R f k * z ^ k) (f z) := laurent hr h hf hz

example : ℂ ≃ₗ[ℂ] LinearMap.ker (delta .hol hr R) :=
  diagonalEquiv (by intro e; cases e) hr h

example : Subsingleton (space .hol (annulus r R) ⧸ LinearMap.range (delta .hol hr R)) :=
  hol_cokernel hr h

example : Function.Surjective (delta .locallyConstant hr R) :=
  constant_surjective hr h

example : globalSpace .smooth ≃ₗ[ℂ] LinearMap.ker (delta .smooth hr R) :=
  kernelEquiv .smooth hr h

example : ¬ FiniteDimensional ℂ (LinearMap.ker (delta .smooth hr R)) :=
  smooth_infinite hr h

example : Function.Surjective (delta .smooth hr R) :=
  smooth_surjective hr h
