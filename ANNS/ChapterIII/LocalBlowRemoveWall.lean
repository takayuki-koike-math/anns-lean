module

public import ANNS.ChapterIII.LocalCrossingAnalytic

/-! # ANNS III.2.71–72. The stratum of positive depth is singular where the depth increases -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1060000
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

/-- At positive depth the point lies on at least one of the walls. -/
theorem locus_subset (v : 0 < n) : locus D a n ⊆ selected D a := by
  intro x hx
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (v.trans_le (mem_locus.mp hx))
  exact ⟨i,mem_here.mp hi⟩

/-- Moving one coordinate away from zero preserves all the other walls
passing through the point. -/
theorem remove_wall (h : Boundary D) {i : ι} (hi : i ∈ here D a x)
    (u : n < (here D a x).card) :
    ¬ setGerm R x (locus D a n) ≤ setGerm R x (D i) := by
  intro e
  obtain ⟨b⟩ := h.charts x
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp (set_le.mp e)
  have hp : b.p ∈ b.map.val.base ⁻¹' W := by
    change b.map.val.base b.p ∈ W
    rwa [b.here]
  have v := (mem_here.mp hi).2
  obtain ⟨z,hz,ne,p⟩ :=
    move_one b.p (ho.preimage b.map.val.base.hom.continuous) hp (b.slot ⟨i,v⟩)
  have t : (here D a x).erase i ⊆ here D a (b.map.val.base z) := by
    intro j hj
    obtain ⟨d,m⟩ := Finset.mem_erase.mp hj
    obtain ⟨l,f⟩ := mem_here.mp m
    refine mem_here.mpr ⟨l,?_⟩
    have w : b.slot ⟨j,f⟩ ≠ b.slot ⟨i,v⟩ :=
      fun q => d (congrArg Subtype.val (b.slot.injective q))
    rw [b.on f,p _ w,b.zero]
    rfl
  apply ne
  apply (b.on v z).mp
  apply hw hz
  apply mem_locus.mpr
  apply le_trans _ (Finset.card_le_card t)
  rw [Finset.card_erase_of_mem hi]
  omega

theorem smooth_locus_bound (h : Boundary D) (v : 0 < n)
    (hx : x ∈ locus D a n) (s : SmoothLocus.At R (locus D a n) x k) :
    (here D a x).card ≤ n := by
  have w := locus_subset v (D := D) (a := a)
  obtain ⟨i,hi,e⟩ := covered h
    (s.irreducible h.space (analytic_germ (union_strata h (a.powersetCard n)) x))
    (set_le.mpr (Eventually.of_forall fun _ => fun hy => w hy))
  exact le_of_not_gt fun u => remove_wall h
    (mem_here.mpr ⟨hi,(set_le.mp e).self_of_nhds hx⟩) u e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
