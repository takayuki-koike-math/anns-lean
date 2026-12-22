module

public import ANNS.ChapterIII.SyncExactCompact

/-! # ANNS III.2.71–72. A single ordered log resolution and its full restrictions -/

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

/-- The same log resolution and ordered factorization are used on
all compact sets. -/
structure ResolvedFamily (π : T ⟶ R) where
  log : LogModification (singularIdeal R) π
  order : OrderedBlowups π (singular R)
  covers : (⋃ t, order.support t) = singular R

namespace ResolvedFamily

theorem exists_family (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Nonempty (ResolvedFamily π) := by
  obtain ⟨T,π,_,a,s,e,_⟩ := ordered_blowups h hr
  exact ⟨T,π,⟨a,s,e⟩⟩

theorem on_square (a : ResolvedFamily π) [LocallyRingedSpace.IsOpenImmersion i.val]
    (d : Square i q₀ π) (c : IsCompact (closure (range i.val.base))) :
    LogResolution (singularIdeal G) q₀ ∧
      Steps q₀ (singular G) (a.order.active (range i.val.base)).ncard ∧
      a.order.ChainAt i (𝟙 G) q₀
        (a.order.labels (range i.val.base) (a.order.active_finite c)) := by
  have s := a.order.relative d c
  rw [SingularLocus.preimage_open] at s
  exact ⟨singular_square a.log d c,s,a.order.decomposition d (a.order.active_finite c)⟩

theorem on_open (a : ResolvedFamily π) (U : Opens R.space)
    (c : IsCompact (closure (U : Set R.space))) :
    (a.order.changes U).Finite ∧
      ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ ((U : Set R.space) ∩ a.order.support t).Nonempty) ∧
        ∃ (J : LocRingSpC) (q : J ⟶ R.restrict U),
          Nonempty (Square (inclusion R U) q π) ∧
          a.order.ChainAt (inclusion R U) (𝟙 _) q l ∧
          Steps q (singular (R.restrict U)) l.length ∧ LogResolution (singularIdeal (R.restrict U)) q := by
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image (inclusion R U) π
  have k : IsCompact (closure (range (inclusion R U).val.base)) := by rwa [OpenLift.incl_range]
  have f := a.order.active_finite k
  obtain ⟨r,s,w⟩ := a.on_square d k
  exact ⟨a.order.finite_changes U c,_,a.order.sorted f,
    fun t => by rw [a.order.mem_labels,OpenLift.incl_range]; rfl,
    J,q,⟨d⟩,w,by rw [a.order.label_count]; exact s,r⟩

theorem compact (a : ResolvedFamily π) (c : IsCompact (singular R)) :
    LogResolution (singularIdeal R) π ∧
      ∃ l : List ℚ, l.SortedLT ∧ (∀ t, t ∈ l ↔ (a.order.center t).Nonempty) ∧
      a.order.ChainAt (𝟙 R) (𝟙 R) π l ∧ Steps π (singular R) l.length := by
  obtain ⟨l,f,g,t⟩ := a.order.compact_chain c
  exact ⟨a.log.compact (by rwa [singular_support a.log.modification.target]),l,f,g,t,t.steps⟩

end ResolvedFamily

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
