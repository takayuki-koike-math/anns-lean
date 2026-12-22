module

public import ANNS.ChapterIII.LocalBlowComposition
public import ANNS.ChapterIII.MarkedContactTrace
public import ANNS.ChapterIII.StrictSubspaceExistence
public import ANNS.ChapterIII.SmoothStageComparison
public import ANNS.ChapterIII.BlowupGluingExistence

/-! # ANNS III.2.71–72. Moving a smooth center from a closed subspace to the possibly singular ambient space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter
open Marked (FiniteIdeal)
variable {I : DefiningIdeal R} {M : FiniteIdeal R} {e : T ≅ M.ideal.object}

/-- Transport a smooth center across any isomorphism. -/
theorem iso_image (u : S ≅ T) {Z : Set S.space} (z : Smooth S Z) :
    Smooth T (u.hom.val.base '' Z) := by
  let _ := iso_open u
  let _ := iso_open u.symm
  have a : AnalyticSubset T (u.hom.val.base '' Z) := by
    have t := analytic_preimage z.1 u.symm.hom
    have r : u.symm.hom.val.base ⁻¹' Z = u.hom.val.base '' Z := by
      ext y
      obtain ⟨x,rfl⟩ := (underlyingHomeo u).surjective y
      change (underlyingHomeo u).symm ((underlyingHomeo u) x) ∈ Z ↔ u.hom.val.base x ∈ u.hom.val.base '' Z
      rw [(underlyingHomeo u).symm_apply_apply]
      exact ⟨fun h => ⟨x,h,rfl⟩,fun h => (preimage_image_eq Z (embedding u.hom).injective).le h⟩
    rwa [r] at t
  apply smooth_on u.hom a (image_subset_range _ _)
  rwa [preimage_image_eq _ (embedding u.hom).injective]

/-- Smoothness of the center in the ambient space does not require that
the latter be nonsingular. -/
theorem smooth_center (e : T ≅ M.ideal.object) (z : Smooth T A) :
    Smooth R ((e.hom ≫ M.ideal.inclusionMap).val.base '' A) := by
  have t := Marked.smooth_image M (iso_image e z)
  rw [image_image] at t
  exact t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
