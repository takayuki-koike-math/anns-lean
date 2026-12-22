import ANNS.ChapterIII.TowerComponentHypersurface

open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Reduction Dimension IdentityGluing Neighbourhoods

variable {R : LocRingSpC}

-- The proof of III.2.71 supplies the exact predicate used by older interfaces.
example : PrincipalizationInput := Marked.principalization_input

example (h : IsComplexSpace R) (hr : Reduced R)
    (d : _root_.IsDiscrete (singular R)) (g : ∀ x ∈ singular R, HypersurfaceAt R x) :
    Parallel.Resolved R :=
  isolated_hypersurfaces h hr d g

example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, Parallel.LocalModel R x ∨ localDim R x ≤ 1 ∨
      (HypersurfaceAt R x ∧ ∃ V : Set R.space, IsOpen V ∧ V ∩ singular R = {x})) :
    Parallel.Resolved R :=
  mixed_2_72 h hr g

example (h : IsComplexSpace R) (hr : Reduced R) (d : _root_.IsDiscrete (singular R))
    (g : ∀ x ∈ singular R, Separated.NearPoint (singularIdeal R) x False False) :
    Parallel.Resolved R :=
  (isolated_germs h hr d).mpr g

example (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x))
    (g : ∀ x ∈ singular R, HypersurfaceNear R (connectedComponentIn (singular R) x)) :
    Parallel.Resolved R :=
  hypersurface_components h hr hc g
