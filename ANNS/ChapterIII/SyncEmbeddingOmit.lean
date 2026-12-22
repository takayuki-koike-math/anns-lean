module

public import ANNS.ChapterIII.SyncDimensionStep

/-! # ANNS III.2.71–72. Bypassing stages beyond the embedding dimension of the overlap -/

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
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {p : A.carrierSpace ⟶ P} {q₀ : B.carrierSpace ⟶ Q}
    {p₁ : A₁.carrierSpace ⟶ U} {q₁ : B₁.carrierSpace ⟶ V}
    {x : A.carrierSpace.space} {y : B.carrierSpace.space}
    {x₁ : A₁.carrierSpace.space} {y₁ : B₁.carrierSpace.space}
    {c : SharedOpen A.carrierSpace B.carrierSpace}
variable {α : SheetPresentation n R P} {β : SheetPresentation n S Q}
    {α₁ : SheetPresentation n T U} {β₁ : SheetPresentation n L V}
    {α₂ : SheetPresentation n N X} {β₂ : SheetPresentation n O Y}
    {I : Set P.space} {J₀ : Set Q.space}

theorem Within.miss (v : Within r Z) (x : Retains r K)
    (f : range w.left.val.base ⊆ K) (h : w.left.val.base ⁻¹' Z = ∅) :
    Nonempty (w.Above π (𝟙 S)) := by
  induction r with
  | chart i => exact SharedOpen.chart_left (f.trans x)
  | blow b => exact SharedOpen.away b (Set.Subset.antisymm
      ((preimage_mono v).trans h.le) (empty_subset _))
  | comp r t ih it =>
    obtain ⟨d⟩ := ih v.1 x.1 f h
    obtain ⟨e⟩ := it (w := d.upper) v.2 x.2 (d.first.full.le.trans (preimage_mono f)) (by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      have k : d.down.val.base y ∈ w.left.val.base ⁻¹' Z := by
        rw [mem_preimage,← d.first.point]
        exact hy
      rw [h] at k
      exact notMem_empty _ k)
    exact ⟨d.appendLeft e⟩

def LocalBound (P : LocRingSpC) (I : Set P.space) (n : ℕ) :=
  ∀ x ∈ I ∩ singular P, EmbeddingAtMost P x n

theorem LocalBound.mono (h : LocalBound P I n) (t : n ≤ m) : LocalBound P I m :=
  fun x e => (h x e).mono t

theorem EmbeddingDrop.bound (v : EmbeddingDrop n φ I) (F : Set U.space) :
    LocalBound U F n := by
  intro x hx
  by_contra t
  have h : x ∈ large U n := ⟨hx.2,t⟩
  rw [v.cleared] at h
  exact notMem_empty _ h

theorem EmbeddingDrop.omit_left (v : EmbeddingDrop n φ I)
    (l : LocalBound Q J₀ n) (t : z.FitsIn I J₀) :
    Nonempty (z.Above φ (𝟙 Q)) := by
  obtain ⟨_,r,s,c⟩ := v.route
  apply c.miss s t.1
  rw [large_preimage,← large_preimage z.right]
  refine Set.eq_empty_of_forall_notMem fun y h => ?_
  exact h.2 (l _ ⟨t.2 ⟨y,rfl⟩,h.1⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
