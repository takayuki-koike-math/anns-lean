module

public import ANNS.ChapterIII.SyncEmbeddingRoute

/-! # ANNS III.2.71–72. Comparing full smoothings with unrelated initial bounds -/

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

namespace EmbeddingRun

theorem same (v : EmbeddingRun n φ I) (u : EmbeddingRun n ψ J₀)
    (f : z.FitsIn I J₀) : Nonempty (z.Above φ ψ) := by
  induction n generalizing P Q with
  | zero =>
    obtain ⟨_,x,s,_⟩ := v
    obtain ⟨_,y,t,_⟩ := u
    exact SharedOpen.charts f s t
  | succ n ih =>
    obtain ⟨_,_,_,_,rfl,a,t⟩ := v
    obtain ⟨_,_,_,_,rfl,b,s⟩ := u
    obtain ⟨e⟩ := a.compare b f
    obtain ⟨d⟩ := ih t s (e.fits f)
    exact ⟨e.comp d⟩

theorem above (v : EmbeddingRun n φ I) (u : EmbeddingRun m ψ J₀)
    (f : z.FitsIn I J₀) (h : m ≤ n) : Nonempty (z.Above φ ψ) := by
  induction n generalizing P with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact v.same u f
  | succ n ih =>
    rcases h.eq_or_lt with rfl|h
    · exact v.same u f
    obtain ⟨_,_,_,_,rfl,a,t⟩ := v
    have b : m ≤ n := Nat.le_of_lt_succ h
    obtain ⟨e⟩ := a.omit_left (u.bound.mono b) f
    obtain ⟨d⟩ := ih t (f.left e) b
    exact ⟨e.appendLeft d⟩

theorem compare (v : EmbeddingRun n φ I) (u : EmbeddingRun m ψ J₀)
    (f : z.FitsIn I J₀) : Nonempty (z.Above φ ψ) := by
  rcases le_total m n with h|h
  · exact v.above u f h
  obtain ⟨e⟩ := u.above v f.flip h
  exact ⟨e.flip⟩

end EmbeddingRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
