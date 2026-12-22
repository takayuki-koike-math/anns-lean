module

public import ANNS.ChapterIII.SyncOrderedBlowups

/-! # ANNS III.2.71–72. Only finitely many nontrivial stages over a relatively compact open -/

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
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}
variable {A₀ B₀ C₀ : LowerSet ℚ} {U₀ : Opens R.space} {t₀ : ℚ}
variable {s₀ : OrderedBlowups π Z}

namespace OrderedBlowups

variable (s : OrderedBlowups π Z)

/-- Labels of centers meeting the full inverse image of K. -/
def active (K : Set R.space) := {t | (K ∩ s.support t).Nonempty}

theorem active_iff :
    t₀ ∈ s.active K ↔
      ((s.level (LowerSet.Iio t₀)).proj.val.base ⁻¹' K ∩ s.center t₀).Nonempty := by
  change (K ∩ s.support t₀).Nonempty ↔ _
  rw [← s.projects]
  exact ⟨by rintro ⟨_,l,x,h,rfl⟩; exact ⟨x,l,h⟩,
    fun ⟨x,l,h⟩ => ⟨_,l,x,h,rfl⟩⟩

theorem active_mono {L : Set R.space} (h : K ⊆ L) : s.active K ⊆ s.active L :=
  fun _ ⟨x,l,g⟩ => ⟨x,h l,g⟩

theorem active_finite (h : IsCompact (closure K)) : (s.active K).Finite := by
  refine (s.finite _ h).subset ?_
  rintro t ⟨x,g,v⟩
  exact ⟨x,subset_closure g,v⟩

theorem active_global (h : IsCompact Z) : (s.active univ).Finite := by
  refine (s.finite Z h).subset ?_
  rintro t ⟨x,_,v⟩
  exact ⟨x,s.inside t v,v⟩

theorem active_univ : s.active univ = {t | (s.center t).Nonempty} := by
  ext t
  rw [active_iff,preimage_univ,univ_inter]
  rfl

theorem iso (l : B₀ ≤ C₀)
    (e : ∀ t : ℚ, t ∈ s.active U₀ → t ∈ C₀ → t ∈ B₀) :
    IsoOver (s.map l) (preOpen (s.level B₀).proj U₀) := by
  let i := inclusion R U₀
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image i (s.level B₀).proj
  have b : range i.val.base = (U₀ : Set R.space) := OpenLift.incl_range _ _
  have a (t : ℚ) (h : t ∉ B₀) (g : t ∈ C₀) : Disjoint (range i.val.base) (s.support t) :=
    Set.disjoint_left.mpr fun x hx hy => h (e t ⟨x,b.le hx,hy⟩ g)
  obtain ⟨w⟩ := s.idle l a d
  apply iso_region w
  rw [d.full,b]
  exact Subset.rfl

/-- Nontriviality is tested on the morphism, not on the size of the
center. A divisor can have a nonempty center and an isomorphic blowup. -/
def changes (U : Opens R.space) : Set ℚ :=
  {t | ¬ IsoOver (s.map (Labels.adjacent t))
    (preOpen (s.level (LowerSet.Iio t)).proj U)}

theorem changes_subset (U : Opens R.space) : s.changes U ⊆ s.active U := by
  intro t h
  by_contra e
  apply h
  apply s.iso
  intro b l m
  by_contra g
  exact e ((Labels.only g m) ▸ l)

theorem finite_changes (U : Opens R.space) (h : IsCompact (closure (U : Set R.space))) :
    (s.changes U).Finite :=
  (s.active_finite h).subset (s.changes_subset U)

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
