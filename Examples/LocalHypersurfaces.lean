import ANNS.ChapterIII.TowerLocallyHypersurface
import ANNS.ChapterIII.PrincipalizationGradient

open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Reduction Dimension IdentityGluing Neighbourhoods

variable {R : LocRingSpC}

-- III.2.72. Both the ambient manifold and chart can depend on the point.
example (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x))
    (g : Marked.LocallyHypersurface R) : Parallel.Resolved R :=
  locally_hypersurface_components h hr hc g

-- The input to the second proof of III.2.57 follows from III.2.71.
example (n : ℕ) : ANNS.ChapterIII.Gradient.PrincipalResolution n :=
  GradientBridge.principal_resolution Marked.principalization_input n

-- We may allow a noncompact singular component if all its points have
-- normal crossing models. The other assumptions are pointwise as well.
example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, localDim R x ≤ 1 ∨ Parallel.LocalModel R x ∨
      (IsCompact (connectedComponentIn (singular R) x) ∧ HypersurfaceAt R x)) :
    Parallel.Resolved R :=
  mixed_components h hr g

-- Reduction to open neighbourhoods of individual singular components.
example (h : IsComplexSpace R) (hr : Reduced R)
    (local_solution : ∀ x ∈ singular R, ∃ (T : LocRingSpC) (i : T ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧
      connectedComponentIn (singular R) x ⊆ range i.val.base ∧
      Parallel.Resolvable T) : Parallel.Resolved R :=
  (by_components h hr).mpr local_solution

-- It suffices to handle open subspaces with connected singular locus.
example (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ U : TopologicalSpace.Opens R.space,
      _root_.IsConnected (singular (R.restrict U)) → Parallel.Resolvable (R.restrict U)) :
    Parallel.Resolved R :=
  (connected_test h hr).mpr g
