module

public import ANNS.ChapterIII.SeparateFiniteSum

/-! # ANNS III.2.71–72. Independent inputs at the finitely many isolated points -/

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

/-- A neighborhood containing just this point of the nonunit locus, with
a finite resolution on that neighborhood. -/
def AtPoint (I : DefiningIdeal R) (x : R.space) (snc inv : Prop) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    range i.val.base ∩ I.support = {x} ∧ ∃ n, Solved (extendIdeal i I) n snc inv

theorem point_family (h : IsComplexSpace R) (hf : I.support.Finite)
    (f : ∀ x ∈ I.support, AtPoint I x snc inv) :
    ∃ r : R.space → ℕ, Family I hf.toFinset (fun x => {x}) r snc inv := by
  have p (x : R.space) : ∃ n : ℕ, x ∈ I.support →
      ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
        range i.val.base ∩ I.support = {x} ∧ Solved (extendIdeal i I) n snc inv := by
    by_cases hx : x ∈ I.support
    · obtain ⟨T,i,hi,e,n,k⟩ := f x hx
      exact ⟨n,fun _ => ⟨T,i,hi,e,k⟩⟩
    exact ⟨0,fun k => False.elim (hx k)⟩
  choose r hr using p
  refine ⟨r,?_,fun x _ => one_analytic h x,?_⟩
  · ext x
    simp
  intro x hx
  obtain ⟨T,i,hi,e,k⟩ := hr x (hf.mem_toFinset.mp hx)
  refine ⟨T,i,hi,e.ge.trans inter_subset_left,?_,k⟩
  intro y hy hne z hz he
  obtain rfl : z = y := he
  exact hne (e.le ⟨hz,hf.mem_toFinset.mp hy⟩)

theorem solve_isolated (a : Base I) (hf : I.support.Finite)
    (f : ∀ x ∈ I.support, AtPoint I x snc inv) : ∃ n, Solved I n snc inv := by
  obtain ⟨_,k⟩ := point_family a.space hf f
  exact ⟨_,Family.solve a k⟩

theorem log_isolated (a : Base I) (hf : I.support.Finite)
    (f : ∀ x ∈ I.support, ∃ (T : LocRingSpC) (i : T ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ range i.val.base ∩ I.support = {x} ∧
      ∃ (S : LocRingSpC) (ρ : S ⟶ T), LogResolution (extendIdeal i I) ρ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := by
  have b (x : R.space) (hx : x ∈ I.support) : AtPoint I x True True := by
    obtain ⟨T,i,hi,e,S,ρ,k⟩ := f x hx
    exact ⟨T,i,hi,e,Solved.of_log k⟩
  obtain ⟨_,k⟩ := solve_isolated a hf b
  obtain ⟨T,π,_,d⟩ := Solved.log a k
  exact ⟨T,π,d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
