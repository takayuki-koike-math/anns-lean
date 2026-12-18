import ANNS.ChapterIII.Desingularization

open CategoryTheory TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry AnalyticGeometry.Resolution

variable {R : LocRingSpC}

example (h : IsComplexManifold R) : LogResolution (singularIdeal R) (𝟙 R) :=
  resolve_smooth h

example (bm : DesingularizationInput) (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ IsoOver π (smoothOpen R) := by
  obtain ⟨T,π,g,_,a,_⟩ := remark_2_72 bm h hr
  exact ⟨T,π,g,a⟩

example (bm : DesingularizationInput) (p : PrincipalizationWithGluing)
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (Reduction.singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π :=
  resolve_singular bm p h hr hc

example (bm : DesingularizationInput) (p : PrincipalizationInput)
    (h : IsComplexSpace R) (hr : Reduced R) [CompactSpace R.space] :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π :=
  compact_space bm p h hr
