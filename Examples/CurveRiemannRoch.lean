import ANNS.ChapterIII.CurveRiemannRoch

noncomputable section

open CategoryTheory ANNS.ChapterIII ANNS.AlgebraicTopology
open ComplexGeometry ComplexGeometry.AnalyticGeometry CurveIndex
open scoped ContinuousMap

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [SecondCountableTopology X]
    {A : Atlas X} (b : A.Pure 1) (L : Picard.Classes A.object)

include b in
example : Function.Surjective (lineOf A.manifold) := onto_divisors b

attribute [local instance] CurveIndex.carrierCompact

example (D : Weil.Divisor A.object) :
    algebraicDegree b (lineOf A.manifold D) =
      ∑ x ∈ pointSupport A.manifold (A.pure_iff.mpr b) D,
        order A.manifold (A.pure_iff.mpr b) D x := by
  exact (divisor_value b D).trans (mass_sum A.manifold (A.pure_iff.mpr b) D)

example {g : ℕ} (e : X ≃ₕ Cell.Surface.Model g) :
    algebraicDegree b (canonicalClass b) = 2 * (g : ℤ) - 2 := formula_219 b e

example {g : ℕ} (e : X ≃ₕ Cell.Surface.Model g) :
    (hZero A.object L : ℤ) - hZero A.object (canonicalClass b - L) =
      algebraicDegree b L + 1 - g := formula_220 b e L

example (h : 2 * (genus A : ℤ) - 2 < algebraicDegree b L) :
    (hZero A.object L : ℤ) = algebraicDegree b L + 1 - genus A :=
  linear_system b L h
