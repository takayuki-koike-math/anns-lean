module

public import ANNS.ChapterIII.LocalBlowInduced

/-! # ANNS III.2.71–72. Ambient lifting of arbitrary finite sequences with smooth centers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1369000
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

/-- Lift the entire finite sequence, retaining the original upper map
on a closed subspace. The number of stages is unchanged. -/
theorem lift_steps (s : Steps ρ A n) :
    ∀ {R : LocRingSpC} {M : FiniteIdeal R} (e : T ≅ M.ideal.object) {W : Set R.space},
      IsComplexSpace R → Reduced R → AnalyticSubset R W → Dense Wᶜ →
      A ⊆ (includeMap e).val.base ⁻¹' W →
      ∃ (G : LocRingSpC) (π : G ⟶ R) (D : FiniteIdeal G) (f : S ≅ D.ideal.object),
        Steps π W n ∧ includeMap f ≫ π = ρ ≫ includeMap e := by
  induction s with
  | @iso T S ρ A a =>
    intro R M e W h hr _ _ _
    obtain ⟨v,rfl⟩ := iso_of_empty a
    refine ⟨R,𝟙 _,M,v ≪≫ e,Steps.identity h hr _,?_⟩
    simp only [includeMap,Iso.trans_hom,Category.comp_id,Category.assoc]
  | @single T S ρ A Z a z =>
    intro R M e W h hr w d r
    have l := smooth_center e a.smooth
    have u : (includeMap e).val.base '' Z ⊆ W := image_subset_iff.mpr (z.trans r)
    obtain ⟨G,π,b,_⟩ := StrictBlowup.Gluing.stage h hr l (d.mono (compl_subset_compl.mpr u))
    obtain ⟨D,f,g⟩ := induced_stage e a b
    exact ⟨G,π,D,f,.single b u,g⟩
  | @comp T S L ρ τ A m n _ _ u v =>
    intro R M e W h hr w d r
    obtain ⟨G,π,D,f,s,p⟩ := u e h hr w d r
    have a := s.over w d
    have c : ρ.val.base ⁻¹' A ⊆ (includeMap f).val.base ⁻¹' (π.val.base ⁻¹' W) := by
      intro x hx
      change (includeMap f ≫ π).val.base x ∈ W
      rw [p]
      exact r hx
    obtain ⟨N,ψ,E,g,t,l⟩ := v f a.source a.sourceReduced (analytic_preimage w π) a.dense c
    exact ⟨N,ψ ≫ π,E,g,s.comp t,by rw [← Category.assoc,l,Category.assoc,p,Category.assoc]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
