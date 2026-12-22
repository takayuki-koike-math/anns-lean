module

public import ANNS.ChapterIII.SeparationInduction

/-! # ANNS III.2.71–72. At most one separation per unordered pair of components -/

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

theorem pending_bound (E : Faces ι) (A : Finset ι) :
    (pending E A).ncard ≤ A.card * (A.card-1) := by
  have hs : pending E A ⊆ (A.offDiag : Set (ι × ι)) :=
    fun _ hp => Finset.mem_offDiag.mpr ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have hl := ncard_le_ncard hs (Finset.finite_toSet _)
  rw [ncard_coe_finset,Finset.offDiag_card] at hl
  rwa [Nat.mul_sub_left_distrib,Nat.mul_one]

theorem choose_bound {E : Faces ι} (hl : 2*n ≤ (pending E A).ncard) :
    n ≤ A.card.choose 2 := by
  rw [Nat.choose_two_right]
  have ht := hl.trans (pending_bound E A)
  omega

theorem finite_bound [Fintype ι] (h : Boundary D) (A : Finset ι) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace D A) (n : ℕ),
      n ≤ A.card.choose 2 ∧ Run f n ∧ IsComplexManifold T ∧
      Steps f (singular (unionSpace D A)) n ∧ Over f (singular (unionSpace D A)) := by
  obtain ⟨T,f,n,hl,t⟩ := finite_separation h A
  exact ⟨T,f,n,choose_bound hl,t⟩

theorem coordinate_bound (Ω : Opens (H m)) :
    ∃ (T : LocRingSpC) (f : T ⟶ unionSpace (plane Ω) Finset.univ) (n : ℕ),
      n ≤ m.choose 2 ∧ Run f n ∧ IsComplexManifold T ∧
      Steps f (singular (unionSpace (plane Ω) Finset.univ)) n ∧
      Over f (singular (unionSpace (plane Ω) Finset.univ)) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    finite_bound (coordinate_boundary Ω) Finset.univ

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
