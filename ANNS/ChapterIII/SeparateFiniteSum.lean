module

public import ANNS.ChapterIII.SeparateFiniteRest

/-! # ANNS III.2.71–72. The sum of the numbers of local blow-ups -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}

theorem Family.solve (a : Base I) (f : Family I F P r snc inv) :
    Solved I (∑ j ∈ F, r j) snc inv := by
  induction F using Finset.induction_on generalizing R with
  | empty =>
    rw [Finset.sum_empty]
    apply Solved.empty a
    rw [f.support]
    simp
  | @insert j F hj ih =>
    obtain ⟨T,i,hi,d,h⟩ := f.first hj
    have hw := f.analytic j (Finset.mem_insert_self _ _)
    have hz := union_analytic P (F := F)
      (fun k hk => f.analytic k (Finset.mem_insert_of_mem hk))
    let b := inclusion R (outside hw)
    have b' := outside_side d.disjoint hw
    have t := ih (a.pull b) (f.rest hj b (OpenLift.incl_range _ _))
    rw [Finset.sum_insert hj]
    exact Solved.pair a hw hz (by rw [f.support,Finset.set_biUnion_insert]) d b' h t

theorem Family.log (a : Base I) (f : Family I F P r True True) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Steps π I.support (∑ j ∈ F, r j) ∧ LogResolution I π :=
  Solved.log a (Family.solve a f)

theorem Family.desingularize (h : IsComplexSpace R) (hr : Reduced R)
    (f : Family (singularIdeal R) F P r snc inv) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧
      Steps π (singular R) (∑ j ∈ F, r j) ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ (snc → Simple T (π.val.base ⁻¹' singular R)) := by
  obtain ⟨T,π,t,k,s,_⟩ := Family.solve (Base.singular h hr) f
  rw [singular_support h] at t s
  have a := t.over (theorem_2_52 h).2.1 (dense_outside h hr)
  exact ⟨T,π,k,t,a,iso_regular a,s⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
