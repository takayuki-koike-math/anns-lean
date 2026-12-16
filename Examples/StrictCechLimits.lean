import ANNS.ChapterII.CechLimitBounded

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Topology OrderedCech.Comparison.FrechetCech
attribute [local instance] StrictPresentation.groups StrictPresentation.modules
    StrictPresentation.structures

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [PolynormableSpace ℂ E] (P : StrictPresentation E)

example (i : ℕ) : IsClosedEmbedding (P.embed i) := P.closed_embedding i

include P in
example : letI := StrictPresentation.uniform E; CompleteSpace E := P.complete_uniform

example (B : Set E) :
    Bornology.IsVonNBounded ℂ B ↔
      ∃ i, B ⊆ Set.range (P.embed i) ∧ Bornology.IsVonNBounded ℂ (P.embed i ⁻¹' B) :=
  P.bounded_iff B
