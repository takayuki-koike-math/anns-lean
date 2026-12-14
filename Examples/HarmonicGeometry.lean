import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ANNS.ChapterI.PuncturedHarmonicEmbedding
import ANNS.ChapterI.LineAronszajn
import ANNS.ChapterI.ManifoldUniqueContinuation

open ANNS ANNS.HarmonicGraph ANNS.UniqueContinuation Set InnerProductSpace
open scoped ContDiff Manifold

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    BallPrinciple (Module.Basis.singleton Unit ℝ) F := line_principle

example (S : Finset ℂ) : ∃ f : ℂ → Fin 5 → ℝ,
    ContDiffOn ℝ ∞ f (punctured S) ∧
    (∀ i,HarmonicOnNhd (fun x ↦ f x i) (punctured S)) ∧
    IsProperMap (fun x : punctured S ↦ f x.val) ∧
    Manifold.IsSmoothEmbedding 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 5 → ℝ) ∞
      (fun x : punctured S ↦ f x.val) := by
  have h := harmonic_embedding S (by rw [Complex.finrank_real_complex])
  generalize hn : 2 * Module.finrank ℝ ℂ + 1 = n at h
  have e : n = 5 := by rw [← hn, Complex.finrank_real_complex]
  clear hn
  subst n
  exact h
