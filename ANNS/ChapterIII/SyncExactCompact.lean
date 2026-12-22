module

public import ANNS.ChapterIII.SyncVisibleDecomposition

/-! # ANNS III.2.71–72. The given global morphism as a finite composite when the exceptional set is compact -/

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
variable {p₀ : N ⟶ J} {l₀ : List ℚ} {f₀ : Finset ℚ}

namespace OrderedBlowups

theorem global_chain (s : OrderedBlowups π Z) (h : (s.active univ).Finite) :
    s.ChainAt (𝟙 R) (𝟙 R) π (s.labels univ h) := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  have e : range (𝟙 R : R ⟶ R).val.base = univ := Set.range_id
  have a := s.decomposition (identitySquare π)
  rw [e] at a
  exact a h

theorem compact_chain (s : OrderedBlowups π Z) (h : IsCompact Z) :
    ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ (s.center t).Nonempty) ∧
      s.ChainAt (𝟙 R) (𝟙 R) π l := by
  have b := s.active_global h
  refine ⟨s.labels univ b,s.sorted b,?_,s.global_chain b⟩
  intro t
  exact (s.mem_labels b).trans (Set.ext_iff.mp s.active_univ t)

theorem compact_steps (s : OrderedBlowups π Z) (h : IsCompact Z) :
    Steps π Z {t | (s.center t).Nonempty}.ncard := by
  have b := s.active_global h
  rw [← s.active_univ,← s.label_count b]
  exact (s.global_chain b).steps

theorem compact_space (s : OrderedBlowups π Z) (h : IsCompact (univ : Set R.space)) :
    Steps π Z {t | (s.center t).Nonempty}.ncard :=
  s.compact_steps (h.of_isClosed_subset (analytic_closed s.target.analytic) (subset_univ _))

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
