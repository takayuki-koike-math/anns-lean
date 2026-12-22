module

public import ANNS.ChapterIII.SeparationIsomorphism
public import ANNS.ChapterIII.ResolutionOpenCrossings
public import ANNS.ChapterIII.IdentityLocalSteps
public import ANNS.ChapterIII.IdentityCrossings

/-! # ANNS III.2.71–72. Preserving the length bound on an open neighbourhood of the singular set -/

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

theorem Desingularizes.restrict (a : Desingularizes R d)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] : Desingularizes T d := by
  obtain ⟨G,π,n,hn,k,v,_,s,b,_⟩ := a
  obtain ⟨S,ρ,m,hm,t,l,⟨D⟩⟩ := smooth_steps i s k
  have e := simple_square D b
  rw [SingularLocus.preimage_open] at t e
  exact of_steps (space_out i v.target) (ReducedFunctions.reduced_open i v.targetReduced)
    l t (hm.trans hn) e

theorem Desingularizes.extend (a : Desingularizes T d)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base) :
    Desingularizes R d := by
  obtain ⟨S,ρ,n,hn,k,_,_,s,b,_⟩ := a
  obtain ⟨G,π,g,l,_,_,⟨D⟩⟩ := extend_singular_steps i h hr hs s k
  exact of_steps h hr l g hn (D.simple l (SingularLocus.analytic h) hs
    (by rwa [SingularLocus.preimage_open]))

theorem neighbourhood_iff (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base) :
    Desingularizes R d ↔ Desingularizes T d :=
  ⟨fun a => a.restrict i,fun a => a.extend i h hr hs⟩

theorem near_2_72 {b : T ⟶ S} {F : ι → Set S.space}
    (h : IsComplexSpace R) (hr : Reduced R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hs : singular R ⊆ range i.val.base)
    (hb : ClosedEmbedding.Presentation b) (k : Boundary F)
    (he : range b.val.base = selected F A) :
    Desingularizes R (A.card.choose 2) :=
  (embedded_2_72 (space_out i h) (ReducedFunctions.reduced_open i hr) hb k he).extend i h hr hs

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
