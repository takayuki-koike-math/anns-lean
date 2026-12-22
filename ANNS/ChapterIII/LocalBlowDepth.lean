module

public import ANNS.ChapterIII.LocalCrossingStage
public import ANNS.ChapterIII.LocalBlowRemoveWall

/-! # ANNS III.2.71–72. Exact smooth locus at every positive branch depth -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation
open Monomial Monomial.LocalCrossing Monomial.Depth
open Branches ANNS.ChapterIII.Coherence
variable {x : R.space} {y : T.space}
variable {D : ι → Set R.space} {a c : Finset ι}
variable {J : DefiningIdeal R}

theorem here_near (h : Boundary D) (a : Finset ι) (x : R.space) :
    ∀ᶠ y in 𝓝 x, here D a y ⊆ here D a x := by
  obtain ⟨b⟩ := h.charts x
  let _ := b.immersion
  filter_upwards [(embedding b.map).isOpen_range.mem_nhds ⟨b.p,b.here⟩] with y hy
  obtain ⟨q,rfl⟩ := hy
  intro i hi
  obtain ⟨v,g⟩ := mem_here.mp hi
  exact mem_here.mpr ⟨v,((b.plane i q).mp g).choose⟩

theorem locus_near (h : Boundary D) (e : (here D a x).card = n) :
    locus D a n =ᶠ[𝓝 x] stratum D (here D a x) := by
  filter_upwards [here_near h a x] with y hy
  rw [mem_locus,← e]
  constructor
  · intro b
    have l := Finset.eq_of_subset_of_card_le hy b
    exact fun i hi => (mem_here.mp (l.ge hi)).2
  intro v
  exact Finset.card_le_card fun i hi => mem_here.mpr ⟨(mem_here.mp hi).1,v _ hi⟩

theorem locus_smooth_iff (h : Boundary D) (v : 0 < n) (hx : x ∈ locus D a n) :
    (∃ k, SmoothLocus.At R (locus D a n) x k) ↔ (here D a x).card = n := by
  refine ⟨fun ⟨k,s⟩ => (smooth_locus_bound h v hx s).antisymm (mem_locus.mp hx),?_⟩
  intro e
  have u : 0 < (here D a x).card := by rwa [e]
  obtain ⟨k,s⟩ := (h.regular (Finset.card_pos.mp u)).1.2 x fun _ i => (mem_here.mp i).2
  exact ⟨k,(SmoothLocus.congr (locus_near h e)).mpr s⟩

theorem depth_smooth_iff (h : Boundary D) (v : 0 < n) {p : (unionSpace D a).space}
    (hx : p ∈ atLeast (unionSpace D a) n) :
    (∃ k, SmoothLocus.At (unionSpace D a) (atLeast (unionSpace D a) n) p k) ↔
      Depth.count (unionSpace D a) p = n := by
  have l : locus D a n ⊆ range (embed D a).val.base :=
    (locus_subset v).trans (embed_range h a).ge
  have e : (defining D a).j '' atLeast (unionSpace D a) n = locus D a n := by
    rw [locus_eq h]
    exact image_preimage_eq_of_subset l
  rw [locus_eq h] at hx
  rw [formula h,← locus_smooth_iff h v (show (embed D a).val.base p ∈ locus D a n from hx)]
  apply exists_congr
  intro k
  have t := SmoothLocus.closed_iff (defining D a) (atLeast (unionSpace D a) n) (n := k) p
  rw [e] at t
  exact t.symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
