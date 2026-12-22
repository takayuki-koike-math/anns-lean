import ANNS.ChapterIII.ComplexSpacePotentials

open ANNS.ChapterII ANNS.ChapterIII ANNS.ChapterII.Ringed CategoryTheory Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry.Potentials Plurisubharmonic.Space
open scoped ContDiff

example {R T : LocRingSpC} (h : IsComplexSpace R) (k : IsComplexSpace T) (f : R ⟶ T)
    {u : T.space → WithBot ℝ} (hu : PshOn (base k) u univ) :
    PshOn (base h) (u ∘ f.val.base) univ :=
  pull_psh h f hu (mapsTo_univ _ _)

example {R : LocRingSpC} (h : IsComplexSpace R) {x : R.space} {u : R.space → ℝ}
    (a : Plurisubharmonic.Space.Patch (base h) x) (hu : CkStrictAt (base h) ∞ u x) :
    InPatch a (joint ∞ strict) u := (strict_joint_any a).mp hu

example {R : LocRingSpC} (h : IsComplexManifold R) {u : R.space → WithBot ℝ} :
    PshOn (base (example_2_31_i h)) u univ ↔ h.chart.atlas.PshOn u univ :=
  manifold_psh h
