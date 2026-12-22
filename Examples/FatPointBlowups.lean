import ANNS.ChapterIII.FatPointBlowups

open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Principal AnalyticGeometry.Crossings
open AnalyticGeometry.Resolution AnalyticGeometry.Surface
open AnalyticGeometry.Surface.FatPoint

attribute [local instance] PointBlowup.Center.separated PointBlowup.Center.countable

example : radical I = J := radical_I
example : radical I ≠ I := nonradical

example (p : P.center.space) : (I₁.atPoint p).IsPrincipal ↔ p ≠ Q.origin :=
  first_principal_iff p

example : ¬ LogResolution I P.down ∧ LogResolution I π ∧ LogResolution (radical I) P.down :=
  example_2_74

example : ∃! D : Cartier.Divisor Q.up.object, DefinesIdeal I₂ D ∧
    Cartier.toWeil Q.smooth D = single E₁ + (2 : ℤ) • single E₂ ∧
    HasSNC (Cartier.toWeil Q.smooth D) := weighted_divisor
