import ANNS.ChapterIII.InducedRestriction

open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry ComplexTangent
open AnalyticGeometry.Integration Reduction Dimension
open Source.Direct Atlas.Potential
open scoped ENat

noncomputable section

variable {R : LocRingSpC} {A : Set R.space} {p n : ℕ}
    {h : IsComplexManifold R} {a : h.chart.atlas.Pure n}
    {B : Global h.chart.atlas}

-- No model or integration current is supplied by the caller.
example (ha : AnalyticSubset R A) (hd : ∀ z,localDim (subspace R A) z = p)
    (hp : 0 < p) (hle : p ≤ n) (hm : AdmissibleAlong h a A p B) :
    ∃! T : StrongDual ℂ (Source.Tests h a (p*2)),Restricts h a A p B T :=
  Source.Direct.remark_2_100 ha hd hp hle hm

variable {C : Source.Centers h a} {K : CompactExhaustion R.space}
    {T : StrongDual ℂ (Source.Test h a C K (p*2))}

example (ht : IsIntegral h a C K A p T) (hp : 0 < p)
    (hm : AdmissibleAlong h a A p B) (P : Data h.chart.atlas) (he : P.toGlobal = B) :
    ∃ M : ∀ x,WedgePatch h a C K T P x,∀ x,
      Source.ClosedRestriction p (M x).form ∧ (M x).Agrees A := by
  obtain ⟨M,H,_⟩ := restriction_2_100_full ht hp hm he
  exact ⟨M,fun x => ⟨(H x).1,(H x).2.2⟩⟩

example (ht : IsIntegral h a C K A p T) (hp : 0 < p)
    {P P' : Data h.chart.atlas} (he : P.toGlobal = P'.toGlobal)
    {x y : R.space} (M : WedgePatch h a C K T P x) (N : WedgePatch h a C K T P' y) :
    CompatiblePatches M N :=
  M.compatible ht hp he N
