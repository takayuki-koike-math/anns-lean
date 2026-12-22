import ANNS.ChapterIII.TowerIsolatedFinite

open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Reduction IdentityGluing Neighbourhoods Separated

variable {R T : LocRingSpC}

example (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base) :
    Parallel.Resolved R ↔ Parallel.Resolved T :=
  neighbourhood_iff i h hr hs

example (h : IsComplexSpace R) (hr : Reduced R)
    (hd : _root_.IsDiscrete (singular R))
    (g : ∀ x ∈ singular R, TowerNear R x True) :
    Parallel.Resolved R :=
  (isolated_iff h hr hd).mpr g

example (p : PrincipalizationInput) (h : IsComplexSpace R) (hr : Reduced R)
    (hd : _root_.IsDiscrete (singular R))
    (g : ∀ x ∈ singular R, NearPoint (singularIdeal R) x False False) :
    Parallel.Resolved R :=
  (isolated_finite_iff p h hr hd).mpr g
