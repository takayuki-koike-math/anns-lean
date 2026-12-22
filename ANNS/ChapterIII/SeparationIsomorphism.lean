module

public import ANNS.ChapterIII.SeparationTower

/-! # ANNS III.2.71–72. Transport of the finite resolution along an isomorphism of reduced spaces -/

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

theorem Desingularizes.transport (a : Desingularizes T d) (e : T ≅ R)
    (h : IsComplexSpace R) (hr : Reduced R) : Desingularizes R d := by
  obtain ⟨S,f,n,hn,k,u,_,s,b,_⟩ := a
  let _ := iso_open e
  have hs := SingularLocus.preimage_open e.hom
  rw [← hs] at s b
  have v := iso_over u.target h u.targetReduced hr e
  exact of_steps h hr k (π := f ≫ e.hom) ((Steps.iso v).comp s) (by omega) b

theorem closed_equiv (ht : IsComplexSpace T) (rt : Reduced T)
    (hs : IsComplexSpace S) (rs : Reduced S)
    (hc : ClosedEmbedding.Presentation c) (hb : ClosedEmbedding.Presentation b)
    (he : range c.val.base = range b.val.base) :
    ∃ e : T ≅ S, e.hom ≫ b = c ∧ e.inv ≫ c = b := by
  obtain ⟨j,hj,_⟩ := StrictBlowup.through hb rfl ht rt c he.le
  obtain ⟨k,hk,_⟩ := StrictBlowup.through hc rfl hs rs b he.ge
  let _ := hc.mono
  let _ := hb.mono
  have hjk : j ≫ k = 𝟙 T := by
    apply (cancel_mono c).mp
    rw [Category.assoc,hk,hj,Category.id_comp]
  have hkj : k ≫ j = 𝟙 S := by
    apply (cancel_mono b).mp
    rw [Category.assoc,hj,hk,Category.id_comp]
  exact ⟨⟨j,k,hjk,hkj⟩,hj,hk⟩

theorem equiv_union (ht : IsComplexSpace T) (rt : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (h : Boundary D)
    (he : range c.val.base = selected D A) :
    ∃ e : T ≅ unionSpace D A, e.hom ≫ embed D A = c ∧ e.inv ≫ c = embed D A :=
  closed_equiv ht rt (complex h A) (red h A) hc (defining D A).presentation
    (he.trans (embed_range h A).symm)

theorem embedded_2_72 (ht : IsComplexSpace T) (rt : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (h : Boundary D)
    (he : range c.val.base = selected D A) :
    Desingularizes T (A.card.choose 2) := by
  obtain ⟨e,_⟩ := equiv_union ht rt hc h he
  exact (selected_2_72 h A).transport e.symm ht rt

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
