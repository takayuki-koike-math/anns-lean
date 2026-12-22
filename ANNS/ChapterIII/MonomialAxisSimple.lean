module

public import ANNS.ChapterIII.MonomialAxisUnion

/-! # ANNS III.2.71–72. Any finite selection has simple normal crossings, including disconnected labels -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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

open Branches
variable {A B : Set R.space}

theorem Boundary.in_label (b : Boundary D) (hi : Components.Irreducible R B)
    (hs : B ⊆ selected D C) : ∃ i ∈ C, B ⊆ D i := by
  induction C using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := hi.1
    obtain ⟨i,hi',_⟩ := hs hp
    exact (Finset.notMem_empty i hi').elim
  | @insert i C _ ih =>
    rw [select_insert] at hs
    rcases hi.2 _ _ (b.analytic i) (b.hypersurface C).2.1 hs with h|h
    · exact ⟨i,Finset.mem_insert_self _ _,h⟩
    obtain ⟨j,hj,hb⟩ := ih h
    exact ⟨j,Finset.mem_insert_of_mem hj,hb⟩

theorem Boundary.normalAt (b : Boundary D) (hx : x ∈ selected D C) :
    NormalAt R (selected D C) x := by
  obtain ⟨a⟩ := b.charts x
  let t := Finset.univ.filter (fun j => ∃ i : through D x, i.val ∈ C ∧ a.slot i = j)
  have ht (i : through D x) (hi : i.val ∈ C) : a.slot i ∈ t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,rfl⟩
  obtain ⟨k,hk,hp⟩ := hx
  refine ⟨⟨a.dim,a.dom,a.map,a.immersion,a.p,a.here⟩,t,⟨_,ht ⟨k,hp⟩ hk⟩,?_⟩
  apply Eventually.of_forall
  intro q
  change a.map.val.base q ∈ selected D C ↔ ∃ i ∈ t, q.val i = a.p.val i
  rw [a.zero]
  constructor
  · rintro ⟨i,hi,hq⟩
    obtain ⟨hh,hz⟩ := (a.plane i q).mp hq
    exact ⟨_,ht ⟨i,hh⟩ hi,hz⟩
  rintro ⟨j,hj,hz⟩
  obtain ⟨i,hc,rfl⟩ := (Finset.mem_filter.mp hj).2
  exact ⟨i.val,hc,(a.on i.property q).mpr hz⟩

theorem Boundary.simple (b : Boundary D) (C : Finset ι) : Simple R (selected D C) := by
  have h := b.hypersurface C
  refine ⟨⟨h,fun _ hp => b.normalAt hp⟩,fun B hb => ?_⟩
  obtain ⟨i,_,hi⟩ := b.in_label hb.1.2.1 hb.1.2.2
  have hd := Weil.component_codim b.space (Weil.constant_manifold b.manifold) h.2.1 h.2.2 hb
  intro p hp
  obtain ⟨d,hm⟩ := (b.one i).1.2 p (hi hp)
  exact ⟨d,contained b.space (b.analytic i) hb.1.1 hi hp
    ((hd p hp).trans ((b.one i).2 p (hi hp)).symm) hm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
