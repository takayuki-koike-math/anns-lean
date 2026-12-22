module

public import ANNS.ChapterIII.SyncQuietInterval

/-! # ANNS III.2.71–72. Two-sided stabilization of cuts on compact sets -/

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
variable {A₀ B₀ C₀ : LowerSet ℚ}
attribute [local instance] LocalBlowups.Chart.opened
variable {τ₀ : L ⟶ T} {p₁ : N ⟶ J}
    {x : AtCut D₀ atlas B₀ u} {y : AtCut D₀ atlas C₀ v}
variable {ι : Type*} {F₀ : ι → LowerSet ℚ} {U₀ : Opens R.space}

namespace Labels

/-- For any finite collection of labels a monotone family of cuts
eventually has the same membership as its supremum on the collection. -/
theorem upper [Preorder ι] (f : Monotone F₀) {s : Set ℚ} (e : s.Finite) :
    ∀ᶠ j in (atTop : Filter ι), ∀ t ∈ s, t ∈ ⨆ i, F₀ i → t ∈ F₀ j := by
  apply e.eventually_all.mpr
  intro t _
  by_cases h : t ∈ ⨆ i, F₀ i
  · change t ∈ ((⨆ i, F₀ i : LowerSet ℚ) : Set ℚ) at h
    rw [LowerSet.coe_iSup] at h
    obtain ⟨i,v⟩ := mem_iUnion.mp h
    exact (eventually_ge_atTop i).mono fun j l _ => f l v
  · exact Eventually.of_forall fun _ g => (h g).elim

theorem lower [Preorder ι] (f : Antitone F₀) {s : Set ℚ} (e : s.Finite) :
    ∀ᶠ j in (atTop : Filter ι), ∀ t ∈ s, t ∈ F₀ j → t ∈ ⨅ i, F₀ i := by
  apply e.eventually_all.mpr
  intro t _
  by_cases h : t ∈ ⨅ i, F₀ i
  · exact Eventually.of_forall fun _ _ => h
  have l : ∃ i, t ∉ F₀ i := by
    by_contra! g
    apply h
    change t ∈ ((⨅ i, F₀ i : LowerSet ℚ) : Set ℚ)
    rw [LowerSet.coe_iInf]
    exact mem_iInter.mpr g
  obtain ⟨i,v⟩ := l
  exact (eventually_ge_atTop i).mono fun j b z => (v (f b z)).elim

end Labels

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

theorem gap_above [Preorder ι] (f : Monotone F₀) (c : IsCompact K) :
    ∀ᶠ j in (atTop : Filter ι), ∀ t : ℚ, t ∉ F₀ j → t ∈ ⨆ i, F₀ i →
      Disjoint K (locus D a t) := by
  filter_upwards [Labels.upper f (finite_labels D a c)] with j h
  exact fun t b g => Set.disjoint_left.mpr fun x hx hy => b (h t ⟨x,hx,hy⟩ g)

theorem gap_below [Preorder ι] (f : Antitone F₀) (c : IsCompact K) :
    ∀ᶠ j in (atTop : Filter ι), ∀ t : ℚ, t ∉ ⨅ i, F₀ i → t ∈ F₀ j →
      Disjoint K (locus D a t) := by
  filter_upwards [Labels.lower f (finite_labels D a c)] with j h
  exact fun t b g => Set.disjoint_left.mpr fun x hx hy => b (h t ⟨x,hx,hy⟩ g)

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
