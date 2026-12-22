module

public import ANNS.ChapterIII.SeparationResidual

/-! # ANNS III.2.71–72. Simple normal crossings on the full inverse image of the singular set -/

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

theorem marked_resolution [Fintype ι] (h : Boundary D) (A : Finset ι) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D A) (n : ℕ), Run f n ∧
      2*n ≤ (pending (faces D) A).ncard ∧ Labelled T (f.val.base ⁻¹' marked D A) :=
  by_count Labelled (fun h hn => final_labels h hn) _ h rfl

theorem resolve_all [Fintype ι] (h : Boundary D) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D Finset.univ) (n : ℕ), Run f n ∧
      n ≤ (Fintype.card ι).choose 2 ∧
      Labelled T (f.val.base ⁻¹' singular (unionSpace D Finset.univ)) := by
  obtain ⟨T,f,n,r,hl,hb⟩ := marked_resolution h Finset.univ
  rw [initial h] at hb
  exact ⟨T,f,n,r,by simpa only [Finset.card_univ] using choose_bound hl,hb⟩

def chosen (A : Finset ι) : A ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩

theorem selected_chosen (D : ι → Set R.space) (A : Finset ι) :
    selected (D ∘ chosen A) Finset.univ = selected D A := by
  ext z
  constructor
  · rintro ⟨j,_,t⟩
    exact ⟨j.val,j.property,t⟩
  rintro ⟨j,hj,t⟩
  exact ⟨⟨j,hj⟩,Finset.mem_univ _,t⟩

theorem chosen_eq (D : ι → Set R.space) (A : Finset ι) :
    unionSpace (D ∘ chosen A) Finset.univ = unionSpace D A :=
  congrArg (fun W => (vanishing R W).object) (selected_chosen D A)

theorem resolve_selected (h : Boundary D) (A : Finset ι) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D A) (n : ℕ), Run f n ∧
      n ≤ A.card.choose 2 ∧ Labelled T (f.val.base ⁻¹' singular (unionSpace D A)) := by
  rw [← chosen_eq]
  simpa only [Fintype.card_coe] using resolve_all (h.relabel (chosen A))

theorem resolve_simple (h : Boundary D) (A : Finset ι) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D A) (n : ℕ), n ≤ A.card.choose 2 ∧
      IsComplexManifold T ∧ Over f (singular (unionSpace D A)) ∧
      Steps f (singular (unionSpace D A)) n ∧ Simple T (f.val.base ⁻¹' singular (unionSpace D A)) := by
  obtain ⟨T,f,n,r,hl,hb⟩ := resolve_selected h A
  exact ⟨_,_,_,hl,r.smooth,r.over (complex h A) (red h A),r.steps,hb.simple⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
