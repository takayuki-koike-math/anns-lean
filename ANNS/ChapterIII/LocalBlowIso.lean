module

public import ANNS.ChapterIII.LocalBlowImage

/-! # ANNS III.2.71–72. Identifying the induced blowup with the prescribed stage over an isomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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

theorem iso_square {e : T ≅ R} (D : Square e.hom ρ π) :
    ∃ f : S ≅ G, f.hom ≫ π = ρ ≫ e.hom := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 G : G ⟶ G).val := iso_open (Iso.refl G)
  have r : range D.lift.val.base = range (𝟙 G : G ⟶ G).val.base := by
    rw [D.full]
    ext x
    exact ⟨fun _ => ⟨x,rfl⟩,fun _ => (underlyingHomeo e).surjective (π.val.base x)⟩
  obtain ⟨f,t⟩ := compare_open D.lift (𝟙 G) r
  rw [Category.comp_id] at t
  exact ⟨f,by rw [t,D.comm]⟩

theorem iso_blowup (e : T ≅ R) (s : Stage ρ A)
    (d : BlowsUp (vanishing R (e.hom.val.base '' A)) π) :
    ∃ f : S ≅ G, f.hom ≫ π = ρ ≫ e.hom := by
  let _ := iso_open e
  have t : BlowsUp (extendIdeal e.hom (vanishing R (e.hom.val.base '' A))) ρ := by
    rw [IdentityGluing.vanishing_pull,preimage_image_eq _ (embedding e.hom).injective]
    exact RegularCenter.universal s
  obtain ⟨D⟩ := RegularCenter.comparison d e.hom t
  exact iso_square D

theorem iso_dense (e : T ≅ R) (d : Dense Aᶜ) : Dense (e.hom.val.base '' A)ᶜ := by
  have a : e.hom.val.base '' Aᶜ ⊆ (e.hom.val.base '' A)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,g⟩
    exact hx ((underlyingHomeo e).injective g ▸ hy)
  apply (d.preimage (underlyingHomeo e).symm.isOpenMap).mono
  exact fun y hy => a ⟨_,hy,(underlyingHomeo e).apply_symm_apply y⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
