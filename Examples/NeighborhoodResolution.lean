import ANNS.ChapterIII.NeighborhoodResolution

section Example0
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

open StrictBlowup.Adapted AnalyticGeometry.Codimension Crossings
variable {m : ℕ}

open StrictBlowup.RegularCenter
variable {k : ℕ}

variable {K : Set R.space}

open ANNS.ChapterIII.ComplexTangent Monomial
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι} {Ω : Opens (H m)}


open Monomial.Separation Reduction LocalCoordinates
open scoped Classical
variable {A : Finset ι} {i j : ι}

open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {c : T ⟶ R} {d : ℕ}

example (h : Boundary D) (A : Finset ι) :
    ∃ (T : LocRingSpC) (π : T ⟶ unionSpace D A), IsComplexManifold T ∧
      Nonempty (Tower π (singular (unionSpace D A))) :=
  (selected_2_72 h A).input

example (a : Desingularizes R d) (U : Opens R.space) :
    Desingularizes (R.restrict U) d := a.restrict (inclusion R U)

example (h : IsComplexSpace R) (hr : Reduced R)
    (U : Opens R.space) (hu : singular R ⊆ U) :
    Desingularizes R d ↔ Desingularizes (R.restrict U) d :=
  neighbourhood_iff (inclusion R U) h hr (by rwa [OpenLift.incl_range])

example (ht : IsComplexSpace T) (rt : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (h : Boundary D)
    (he : range c.val.base = selected D A) :
    Desingularizes T (A.card.choose 2) :=
  embedded_2_72 ht rt hc h he

example {b : T ⟶ S} (h : IsComplexSpace R) (hr : Reduced R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hs : singular R ⊆ range i.val.base)
    (hb : ClosedEmbedding.Presentation b) (a : Labelled S (range b.val.base)) :
    ∃ (L : LocRingSpC) (π : L ⟶ R), IsComplexManifold L ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple L (π.val.base ⁻¹' singular R) ∧
      (∃ n, Steps π (singular R) n) ∧
      ∃ t : Tower π (singular R), Prefix.Stationary t ∧ ∀ U : Opens R.space,
        {k : ℕ | ¬ IsoOver (t.edge k) (preOpen (t.initial k) U)}.Finite :=
  Separation.remark_2_72 h hr i hs hb a

example (Ω : Opens (H 2)) (h : IsComplexSpace T) (hr : Reduced T)
    {c : T ⟶ model Ω} (hc : ClosedEmbedding.Presentation c)
    (he : ∀ z : Ω, z ∈ range c.val.base ↔ ∃ i, z.val i = 0) :
    Desingularizes T 1 := (coordinates_2_72 h hr hc he).mono (by decide)

end
end Example0
