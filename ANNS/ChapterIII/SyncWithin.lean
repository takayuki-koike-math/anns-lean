module

public import ANNS.ChapterIII.SyncTogether

/-! # ANNS III.2.71–72. A support criterion for skipping a whole sequence of controlled transforms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}

/-- Every center of the route lies above the original set Z. -/
def Within : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Route π k → Set R.space → Prop
  | _,_,_,_,@Route.chart _ _ _ _,_ => True
  | _,_,_,_,@Route.blow _ _ _ K _,Z => K ⊆ Z
  | _,_,_,_,@Route.comp _ _ _ π _ _ _ r t,Z => Within r Z ∧ Within t (π.val.base ⁻¹' Z)

theorem Within.mono (v : Within r Z) (p : Z ⊆ K) : Within r K := by
  induction r with
  | chart i => exact trivial
  | blow b => exact Set.Subset.trans v p
  | comp r t ih it => exact ⟨ih v.1 p,it v.2 (preimage_mono p)⟩

theorem within_locus (h : IsComplexManifold R) (v : r.Follow A n C) :
    Within r (locus A.ideal n) := by
  induction r with
  | chart i => exact trivial
  | blow b =>
    obtain ⟨p,rfl⟩ := v
    exact (centre_iff h A.finite b.smooth).mp p
  | comp r t ih it =>
    obtain ⟨B,p,q⟩ := v
    exact ⟨ih h p,(it (r.manifold h) q).mono (p.loci h)⟩

theorem Pairs.Fixed.disjoint (w : a.Fixed Z ∅) (p : K ⊆ Z) : a.Fixed K ∅ := by
  intro G i j _ _ l
  exact Set.Subset.antisymm ((preimage_mono p).trans (w l).le) (empty_subset _)

/-- The skipped steps can be detected on the original targets,
including the case where the marked locus misses every overlap. -/
theorem Within.detached (v : Within r Z) (e : a.Generated) (w : a.Fixed Z ∅) :
    Detached a r := by
  induction r generalizing S with
  | chart i => exact trivial
  | blow b => exact w.disjoint v
  | @comp R T N π τ k d r t ih it =>
    have b := ih v.1 e w
    exact ⟨b,it v.2 (b.left e) (w.left e π)⟩

theorem detached_locus (h : IsComplexManifold R) (v : r.Follow A n C)
    (e : a.Generated) (w : a.Fixed (locus A.ideal n) ∅) : Detached a r :=
  (within_locus h v).detached e w

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
