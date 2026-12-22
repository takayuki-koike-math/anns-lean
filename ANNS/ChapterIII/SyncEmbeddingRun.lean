module

public import ANNS.ChapterIII.SyncEmbeddingExist

/-! # ANNS III.2.71–72. Compatible reductions to nonsingular spaces over compacta -/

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

/-- A finite history ending in a smooth neighborhood. The integer is an
upper bound on the initial local embedding dimensions on the specified
compact set, independent of the number of blowups. -/
def EmbeddingRun : ℕ → {P U : LocRingSpC} → (U ⟶ P) → Set P.space → Prop
  | 0,P,U,φ,I => LocalBound P I 0 ∧ LocallyRingedSpace.IsOpenImmersion φ.val ∧
      I ⊆ range φ.val.base ∧ IsComplexManifold U
  | n+1,P,U,φ,I => LocalBound P I (n+1) ∧
      ∃ (X : LocRingSpC) (f : X ⟶ P) (g : U ⟶ X), φ = g ≫ f ∧ EmbeddingDrop n f I ∧
        EmbeddingRun n g (f.val.base ⁻¹' I)

namespace EmbeddingRun

theorem bound (v : EmbeddingRun n φ I) : LocalBound P I n := by
  cases n with
  | zero | succ _ => exact v.1

theorem build (h : IsComplexSpace P) (hr : Reduced P) (c : IsCompact I)
    (b : LocalBound P I n) : ∃ (U : LocRingSpC) (φ : U ⟶ P), EmbeddingRun n φ I := by
  induction n generalizing P with
  | zero =>
    let j := inclusion P (smoothOpen P)
    have e : I ⊆ range j.val.base := by
      rw [OpenLift.incl_range]
      intro y hy
      by_contra s
      exact s (EmbeddingAtMost.regular_zero h hr (b y ⟨hy,s⟩))
    refine ⟨_,j,b,inferInstance,e,?_⟩
    apply (manifold_iff_nonSingular (space_out j h)).mpr
    intro x
    by_contra d
    have k : x ∈ singular _ := d
    rw [← SingularLocus.preimage_open j] at k
    exact k x.property
  | succ n ih =>
    obtain ⟨X,f,x,t,e,k⟩ := drop_embedding h hr c b
    obtain ⟨U,g,u⟩ := ih t e k (x.bound _)
    exact ⟨U,g ≫ f,b,X,f,g,rfl,x,u⟩

theorem compact (h : IsComplexSpace P) (hr : Reduced P) (c : IsCompact I) :
    ∃ (U : LocRingSpC) (φ : U ⟶ P) (n : ℕ), EmbeddingRun n φ I := by
  obtain ⟨n,b⟩ := EmbeddingAtMost.compact h hr (c.inter_right (singular_closed P))
  obtain ⟨U,φ,x⟩ := build h hr c b
  exact ⟨U,φ,n,x⟩

end EmbeddingRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
