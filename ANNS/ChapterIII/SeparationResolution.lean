module

public import ANNS.ChapterIII.SeparationNeighbourhood

/-! # ANNS III.2.71–72. III.2.72 near the singular set in a finite labelled normal-crossing model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

variable {c : T ⟶ R} {b : S ⟶ R} {f : S ⟶ T} {d k : ℕ}

/-- Full geometric conclusion, even for open sets without compact closure. -/
def FiniteResolution (R : LocRingSpC) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Over π (singular R) ∧
    IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧
    (∃ n, Steps π (singular R) n) ∧
    ∃ t : Tower π (singular R), Prefix.Stationary t ∧ ∀ U : Opens R.space,
      {k : ℕ | ¬ IsoOver (t.edge k) (preOpen (t.initial k) U)}.Finite

theorem Desingularizes.finite (a : Desingularizes R d) : FiniteResolution R := by
  obtain ⟨T,π,n,_,k,v,e,s,b,t⟩ := a
  exact ⟨T,π,k,v,e,b,⟨n,s⟩,t⟩

theorem finite_iff (h : IsComplexSpace R) (hr : Reduced R) :
    FiniteResolution R ↔ ∃ d, Desingularizes R d := by
  constructor
  · rintro ⟨T,π,k,_,_,b,⟨n,s⟩,_⟩
    exact ⟨n,of_steps h hr k s le_rfl b⟩
  rintro ⟨_,a⟩
  exact a.finite

theorem Labelled.resolve (a : Labelled R (range c.val.base))
    (ht : IsComplexSpace T) (rt : Reduced T) (hc : ClosedEmbedding.Presentation c) :
    FiniteResolution T := by
  obtain ⟨ι,t,D,h,he⟩ := a
  exact (embedded_2_72 ht rt hc h he).finite

theorem remark_2_72 {b : T ⟶ S} (h : IsComplexSpace R) (hr : Reduced R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hs : singular R ⊆ range i.val.base)
    (hb : ClosedEmbedding.Presentation b) (a : Labelled S (range b.val.base)) :
    FiniteResolution R := by
  obtain ⟨ι,t,D,k,he⟩ := a
  exact (near_2_72 h hr i hs hb k he).finite

theorem coordinates_2_72 (ht : IsComplexSpace T) (rt : Reduced T)
    {c : T ⟶ model Ω} (hc : ClosedEmbedding.Presentation c)
    (he : ∀ z : Ω, z ∈ range c.val.base ↔ ∃ i, z.val i = 0) :
    Desingularizes T (m.choose 2) := by
  have e : range c.val.base = selected (plane Ω) Finset.univ := by
    ext z
    exact (he z).trans ⟨fun ⟨i,hi⟩ => ⟨i,Finset.mem_univ _,hi⟩,
      fun ⟨i,_,hi⟩ => ⟨i,hi⟩⟩
  simpa only [Finset.card_univ,Fintype.card_fin] using
    embedded_2_72 ht rt hc (coordinate_boundary Ω) e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
