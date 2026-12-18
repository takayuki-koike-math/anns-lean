import ANNS.ChapterIII.LogResolutions

open CategoryTheory TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry AnalyticGeometry.Resolution

variable {R T : LocRingSpC} {I : DefiningIdeal R} {π : T ⟶ R}

example (h : IsComplexManifold R) : LogResolution (unitIdeal R) (𝟙 R) :=
  unit_log h

example (b : LogResolution I π) :
    ∃! D : Cartier.Divisor T, DefinesIdeal (Cartier.Pullback.extendIdeal π I) D ∧
      Crossings.HasSNC (Cartier.toWeil b.smooth D) :=
  b.formula_168

example (b : LogResolution I π) (x : T.space) (hx : π.val.base x ∈ I.support) :
    Monomial (Cartier.Pullback.extendIdeal π I) x := b.monomial hx

example (bm : PrincipalizationInput) (h : IsComplexManifold R) [CompactSpace R.space]
    (hi : I.IsCoherent) (hn : NonzeroOnComponents I) :
    ∃ (Y : LocRingSpC) (ρ : Y ⟶ R), LogResolution I ρ :=
  compact_resolution bm h hi hn
