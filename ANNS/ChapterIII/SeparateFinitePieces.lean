module

public import ANNS.ChapterIII.SeparateFiniteGoal

/-! # ANNS III.2.71–72. Independent local inputs on a finite family of closed pieces -/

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

theorem Solved.pair [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion b.val] (a : Base I)
    (hw : AnalyticSubset R W) (hz : AnalyticSubset R Z)
    (e : I.support = W ∪ Z) (f : Side i W Z) (g : Side b Z W)
    (u : Solved (extendIdeal i I) n snc inv) (v : Solved (extendIdeal b I) m snc inv) :
    Solved I (n+m) snc inv := by
  have h : PairBase R W Z := ⟨a.space,a.reduced,hw,hz,
    by rw [← e]; exact a.dense,by rw [← e]; exact a.outside⟩
  obtain ⟨S,ρ,s,k,r,p⟩ := u
  obtain ⟨N,σ,t,l,q,z⟩ := v
  rw [f.support e] at s r
  rw [g.support (e.trans (union_comm _ _))] at t q
  obtain ⟨G,π,w,hG,⟨D⟩,⟨B⟩⟩ := pair_steps h f g s t k l
  refine ⟨G,π,by rwa [e],hG,fun c => ?_,fun d => ?_⟩
  · rw [e,preimage_union]
    exact simple_disjoint (D.simple hG hw f.covers (r c)) (B.simple hG hz g.covers (q c))
      (Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp f.disjoint hx hy)
  exact pair_invertible h e f g D B (p d) (z d)

/-- Only the piece indexed by j meets its chosen open neighborhood.
No disjointness of the open neighborhoods themselves is required. -/
structure Family (I : DefiningIdeal R) (F : Finset α) (P : α → Set R.space)
    (r : α → ℕ) (snc inv : Prop) : Prop where
  support : I.support = ⋃ j ∈ F, P j
  analytic : ∀ j ∈ F, AnalyticSubset R (P j)
  piece : ∀ j ∈ F, ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    P j ⊆ range i.val.base ∧ (∀ k ∈ F, k ≠ j → range i.val.base ⊆ (P k)ᶜ) ∧
      Solved (extendIdeal i I) (r j) snc inv

theorem union_analytic (P : α → Set R.space) (a : ∀ j ∈ F, AnalyticSubset R (P j)) :
    AnalyticSubset R (⋃ j ∈ F, P j) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
    exact empty_analytic _
  | @insert j F hj ih =>
    rw [Finset.set_biUnion_insert]
    exact Branches.analytic_union (a j (Finset.mem_insert_self _ _))
      (ih fun k hk => a k (Finset.mem_insert_of_mem hk))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
