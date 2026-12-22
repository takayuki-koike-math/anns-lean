module

public import ANNS.ChapterIII.InitialResolutionLocal

/-! # ANNS III.2.71–72. The global number of stages is bounded by the sum of local bounds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification IdentityGluing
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
open OpenRestriction Separated
variable {x : R.space} {K : Set R.space}
open PointBlowup PointPrincipal
open IsLocalRing

theorem bounded_finite (a : Base I) (hf : I.support.Finite) (l : R.space → ℕ)
    (f : ∀ x ∈ I.support, BoundAt I x (l x)) :
    ∃ (T : LocRingSpC) (φ : T ⟶ R) (n : ℕ), n ≤ ∑ x ∈ hf.toFinset, l x ∧
      Steps φ I.support n ∧ LogResolution I φ := by
  have p (x : R.space) : ∃ n ≤ l x, x ∈ I.support →
      ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
        range i.val.base ∩ I.support = {x} ∧ Solved (extendIdeal i I) n True True := by
    by_cases hx : x ∈ I.support
    · obtain ⟨T,i,hi,e,n,hn,k⟩ := f x hx
      exact ⟨n,hn,fun _ => ⟨T,i,hi,e,k⟩⟩
    exact ⟨0,Nat.zero_le _,fun k => False.elim (hx k)⟩
  choose r hr e using p
  have b : Family I hf.toFinset (fun x => {x}) r True True := by
    refine ⟨?_,fun x _ => one_analytic a.space x,?_⟩
    · ext x
      simp
    intro x hx
    obtain ⟨T,i,hi,h,k⟩ := e x (hf.mem_toFinset.mp hx)
    refine ⟨T,i,hi,h.ge.trans inter_subset_left,?_,k⟩
    rintro y hy hne z hz rfl
    exact hne (h.le ⟨hz,hf.mem_toFinset.mp hy⟩)
  obtain ⟨T,φ,s,k⟩ := b.log a
  exact ⟨T,φ,_,Finset.sum_le_sum (fun x _ => hr x),s,k⟩

theorem bounded_near (a : Base I) (hc : IsCompact K) (d : IsolatedAlong I.support K)
    (f : ∀ x ∈ K ∩ I.support, BoundAt I x n) :
    ∃ U : Opens R.space, K ⊆ U ∧ (U : Set R.space) ∩ I.support = K ∩ I.support ∧
      ∃ (T : LocRingSpC) (φ : T ⟶ R.restrict U) (m : ℕ),
        m ≤ (K ∩ I.support).ncard * n ∧ Steps φ (Resolution.restrict I U).support m ∧
          LogResolution (Resolution.restrict I U) φ := by
  have hw := analytic_closed a.analytic
  have hf := finite_along hw hc d
  obtain ⟨U,hu,e⟩ := exact_neighborhood hw d
  have b := restrict_bij U I
  rw [e] at b
  have hs : (Resolution.restrict I U).support.Finite :=
    (hf.preimage (embedding (inclusion R U)).injective.injOn).subset b.mapsTo
  obtain ⟨T,φ,m,hm,t,k⟩ := bounded_finite (a.pull (inclusion R U)) hs (fun _ => n)
    (fun y hy => (f _ (b.mapsTo hy)).pull (inclusion R U) (y := y))
  refine ⟨U,hu,e,T,φ,m,?_,t,k⟩
  rw [← b.ncard_eq]
  rw [Finset.sum_const,smul_eq_mul] at hm
  rwa [← Set.ncard_eq_toFinset_card _ hs] at hm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
