module

public import ANNS.ChapterIII.CurveLiftInvertible

/-! # ANNS III.2.71–72. Simultaneously maximizing the germ images above a finite set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

/-- A finite sequence over A together with a factorization of f. -/
structure Lifted (f : N ⟶ R) (A : Set R.space) where
  object : LocRingSpC
  projection : object ⟶ R
  lift : N ⟶ object
  length : ℕ
  steps : Steps projection A length
  eq : lift ≫ projection = f

def Lifted.start (a : Over f A) : Lifted f A where
  object := R
  projection := 𝟙 R
  lift := f
  length := 0
  steps := Steps.identity a.target a.targetReduced A
  eq := Category.comp_id _

theorem Lifted.over (P : Lifted f A) (a : Over f A) : Over P.projection A :=
  P.steps.over a.analytic a.downstairs

def Lifted.Below (P Q : Lifted f A) : Prop := ∀ x, level x P.eq ≤ level x Q.eq

def Lifted.MaximalOn (P : Lifted f A) (K : Set R.space) : Prop :=
  ∀ Q : Lifted f A, P.Below Q → ∀ x ∈ K, level x Q.eq ≤ level x P.eq

/-- Increasing one fibre never requires a decrease at an earlier fibre.
There is no uniform bound on the number of branches in the hypothesis. -/
theorem maximize (a : Over f A) (hf : FiniteMap f) (hk : K.Finite) :
    ∃ P : Lifted f A, P.MaximalOn K := by
  induction K, hk using Set.Finite.induction_on with
  | empty => exact ⟨.start a,fun _ _ _ hx => False.elim hx⟩
  | @insert x K _ _ ih =>
    obtain ⟨P,hP⟩ := ih
    let C : Set (Bounds f x) := {M | ∃ Q : Lifted f A, P.Below Q ∧ level x Q.eq = M}
    have hc : C.Nonempty := ⟨_,P,fun _ => le_rfl,rfl⟩
    obtain ⟨_,⟨Q,hQ,rfl⟩,hm⟩ := (acc a.target a.source hf x).has_min C hc
    refine ⟨Q,fun V hV t ht => ?_⟩
    have hv : P.Below V := fun p => le_trans (hQ p) (hV p)
    rcases ht with (rfl | ht)
    · by_contra hn
      exact hm _ ⟨V,hv,rfl⟩ (lt_of_le_not_ge (hV _) hn)
    · exact le_trans (hP V hv t ht) (hQ t)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
