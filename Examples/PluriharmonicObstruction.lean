import ANNS.ChapterIII.PluriharmonicObstruction

open Set ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Pluriharmonic Pluriharmonic.Punctured
open ComplexGeometry.HarmonicSequence

example {X : TopCat.{0}} [ContractibleSpace X] (A : Atlas X) {f : X → ℝ}
    (h : A.PluriharmonicOn (fun y ↦ (f y : ℂ)) univ) : A.AsRealPart f univ :=
  exercise_2_78_contractible h

example (f : ℂ → ℂ) (hf : On domain f) : ∃! c, Represents f c := exercise_2_79 hf

example : period logNorm = (Real.pi:ℂ) * Complex.I := logNorm_period

example : Module.finrank ℂ (HH ⧸ LinearMap.range globalAdd) = 1 := quotient_finrank

example : HarmonicSequence.quotient (Submodule.Quotient.mk logSection) = 1 := quotient_log

example : Function.Injective quotientInjection := quotientInjection_injective
