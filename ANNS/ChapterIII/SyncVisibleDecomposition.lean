module

public import ANNS.ChapterIII.SyncActiveInduction

/-! # ANNS III.2.71–72. Exact finite decomposition on any full restriction with finitely many centers -/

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

variable [LocallyRingedSpace.IsOpenImmersion i.val]

def labels (s : OrderedBlowups π Z) (K : Set R.space) (h : (s.active K).Finite) : List ℚ :=
  h.toFinset.sort (· ≤ ·)

theorem sorted (s : OrderedBlowups π Z) (h : (s.active K).Finite) :
    (s.labels K h).SortedLT := Finset.sortedLT_sort _

theorem mem_labels (s : OrderedBlowups π Z) (h : (s.active K).Finite) :
    t₀ ∈ s.labels K h ↔ t₀ ∈ s.active K := by
  rw [labels,Finset.mem_sort,h.mem_toFinset]

theorem label_count (s : OrderedBlowups π Z) (h : (s.active K).Finite) :
    (s.labels K h).length = (s.active K).ncard := by
  rw [labels,Finset.length_sort,Set.ncard_eq_toFinset_card _ h]

/-- Any given full restriction of π, with exactly the sorted list of
visible labels and no empty centers inserted. -/
theorem decomposition (s : OrderedBlowups π Z) (d : Square i q₀ π)
    (h : (s.active (range i.val.base)).Finite) :
    s.ChainAt i (𝟙 G) q₀ (s.labels (range i.val.base) h) := by
  obtain ⟨N,p,⟨e⟩,k⟩ := s.entire (i := i) h.toFinset (fun _ => h.mem_toFinset)
  obtain ⟨u,_,l⟩ := compare_square d e
  have g := OpenRestriction.modification d s.target
  rw [← l]
  exact k.pre_iso u g.source g.sourceReduced

theorem steps (s : OrderedBlowups π Z) (d : Square i q₀ π)
    (h : (s.active (range i.val.base)).Finite) :
    Steps q₀ (i.val.base ⁻¹' Z) (s.active (range i.val.base)).ncard := by
  rw [← s.label_count h]
  exact (s.decomposition d h).steps

theorem relative (s : OrderedBlowups π Z) (d : Square i q₀ π)
    (c : IsCompact (closure (range i.val.base))) :
    Steps q₀ (i.val.base ⁻¹' Z) (s.active (range i.val.base)).ncard :=
  s.steps d (s.active_finite c)

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
