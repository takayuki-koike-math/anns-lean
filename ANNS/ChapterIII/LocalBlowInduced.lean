module

public import ANNS.ChapterIII.LocalBlowIso

/-! # ANNS III.2.71–72. The prescribed stage occurs on a closed subspace of the ambient blowup -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1690000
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

/-- A closed subspace, with a choice of identification of its source. -/
abbrev includeMap (e : T ≅ M.ideal.object) : T ⟶ R := e.hom ≫ M.ideal.inclusionMap

theorem image_ideal (e : T ≅ M.ideal.object) :
    range (includeMap e).val.base = M.ideal.support := by
  rw [← M.ideal.inclusion_range]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨e.hom.val.base p,rfl⟩
  rintro ⟨q,rfl⟩
  obtain ⟨p,rfl⟩ := (underlyingHomeo e).surjective q
  exact ⟨p,rfl⟩

theorem induced_stage (e : T ≅ M.ideal.object)
    (s : Stage ρ A) (b : Stage π ((includeMap e).val.base '' A)) :
    ∃ (D : FiniteIdeal G) (f : S ≅ D.ideal.object),
      includeMap f ≫ π = ρ ≫ includeMap e := by
  let i := M.ideal.inclusionMap
  let L := e.hom.val.base '' A
  have r : (includeMap e).val.base '' A = i.val.base '' L := by
    unfold L
    rw [image_image]
    rfl
  rw [r] at b
  have a := analytic_support M.ideal M.finite
  let _ : LocallyRingedSpace.IsOpenImmersion e.inv.val := iso_open e.symm
  have g := space_out e.inv s.over.target
  have v := ReducedFunctions.reduced_open e.inv s.over.targetReduced
  have h : i.val.base ⁻¹' (i.val.base '' L) = L :=
    preimage_image_eq _ M.ideal.presentation.closed.isEmbedding.injective
  have d : Dense (i.val.base ⁻¹' (i.val.base '' L)ᶜ) := by
    rw [preimage_compl,h]
    exact iso_dense e s.over.downstairs
  have t := StrictBlowup.restrict_center b.over (RegularCenter.universal b)
    M.ideal.presentation M.ideal.inclusion_range g v a
    ((image_subset_range i.val.base L).trans M.ideal.inclusion_range.le) d
  obtain ⟨q,z,_,u⟩ := t
  rw [h] at u
  obtain ⟨f,j⟩ := iso_blowup e s u
  have y := strict_analytic π b.over.source b.smooth.1 a
  refine ⟨⟨_,finite_vanishing b.over.source y⟩,f,?_⟩
  unfold includeMap
  rw [Category.assoc,← z,← Category.assoc,j,Category.assoc]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
