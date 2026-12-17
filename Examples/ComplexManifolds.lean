import ANNS.ChapterIII.ComplexManifolds

noncomputable section

open CategoryTheory TopologicalSpace
open ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Manifold ContDiff LinearAlgebra.Projectivization

variable {R S : LocRingSpC} {x : R.space} {n m : ℕ}

example (h : IsComplexManifold R) (k : IsComplexManifold S)
    {f : R.space → S.space} (hf : h.chart.Hol k.chart f) :
    ∃! g : R ⟶ S, ∀ p, g.val.base p = f p :=
  h.chart.unique_map k.chart hf

example (h : IsComplexManifold R) :
    Sections R.space ⊤ ≃ {f : R.space → ℂ // h.chart.atlas.Regular Atlas.line f} :=
  h.chart.functions

example (h : IsComplexManifold R) (V : Opens R.space) :
    IsComplexManifold (R.restrict V) :=
  example_2_3_open h V

example : IsRiemannSurface (ProjectiveAtlas.standard 1).object := riemann_sphere

example (p : ℙ ℂ (H (n + 1))) (q : ℙ ℂ (H (n + 1))) :
    ∃ l : H (n+1) →L[ℂ] ℂ, p ∈ ANNS.Projective.chartDomain l ∧ q ∈ ANNS.Projective.chartDomain l :=
  ANNS.Projective.common_chart p q

example : PureDim ((Atlas.plain n).prod (ProjectiveAtlas.standard m)).object (n+m) :=
  (affine_projective n m).2

example (h : IsComplexManifold R) : Coherence.CoherentRing (structureSheaf R) :=
  (corollary_2_5 h).1

example (h : IsComplexManifold R) : IsNoetherianRing (R.space.presheaf.stalk x) :=
  ((corollary_2_5 h).2 x).1

example (h : IsComplexManifold R) : UniqueFactorizationMonoid (R.space.presheaf.stalk x) :=
  ((corollary_2_5 h).2 x).2.2

example (h : ModeledAt R x 0) : LocalRing R x ≃+* ℂ :=
  corollary_2_5_zero h

example (n : ℕ) : Coherence.CoherentRing
    (structureSheaf (ProjectiveAtlas.standard n).object) :=
  corollary_2_5_coherent (ProjectiveAtlas.standard_manifold n).1

example {X : Type} [TopologicalSpace X] {A : Atlas X} (h : A.Pure n) :
    letI := h.charted
    IsManifold 𝓘(ℝ,H n) ∞ X ∧ ANNS.OrientedAtlasIntegral.OrientedCover h.coord :=
  ⟨h.real ∞,h.orientedCover⟩
