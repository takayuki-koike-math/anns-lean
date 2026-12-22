module

public import ANNS.ChapterIII.SyncProfileFamily
public import ANNS.ChapterIII.LocalBlowGlobal
public import ANNS.ChapterIII.SamuelNearSmooth

/-! # ANNS III.2.71–72. Two presentations of a common open and full squares above it -/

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

/-- A common open subspace of two spaces, possibly singular. -/
structure SharedOpen (R S : LocRingSpC) where
  base : LocRingSpC
  left : base ⟶ R
  right : base ⟶ S
  lOpen : LocallyRingedSpace.IsOpenImmersion left.val
  rOpen : LocallyRingedSpace.IsOpenImmersion right.val

attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen

namespace SharedOpen

variable (w : SharedOpen R S)

def flip : SharedOpen S R := ⟨w.base,w.right,w.left,w.rOpen,w.lOpen⟩

def Matches (x : R.space) (y : S.space) :=
  ∃ z : w.base.space, w.left.val.base z = x ∧ w.right.val.base z = y

def FitsIn (K : Set R.space) (E : Set S.space) :=
  range w.left.val.base ⊆ K ∧ range w.right.val.base ⊆ E

/-- Both projections to the original spaces are restricted over exactly
the specified open, including every point of each exceptional fiber. -/
structure Above (π : T ⟶ R) (ρ : L ⟶ S) where
  top : LocRingSpC
  down : top ⟶ w.base
  first : Square w.left down π
  second : Square w.right down ρ

namespace Above

variable {w} (v : w.Above π ρ)

def upper : SharedOpen T L :=
  ⟨v.top,v.first.lift,v.second.lift,v.first.immersion,v.second.immersion⟩

def flip : w.flip.Above ρ π := ⟨v.top,v.down,v.second,v.first⟩

def comp (z : v.upper.Above τ θ) : w.Above (τ ≫ π) (θ ≫ ρ) :=
  ⟨z.top,z.down ≫ v.down,v.first.compose z.first,v.second.compose z.second⟩

theorem lower {x : T.space} {y : L.space} (t : v.upper.Matches x y) :
    w.Matches (π.val.base x) (ρ.val.base y) := by
  obtain ⟨z,rfl,rfl⟩ := t
  exact ⟨v.down.val.base z,(v.first.point z).symm,(v.second.point z).symm⟩

theorem fits (h : w.FitsIn K E) : v.upper.FitsIn (π.val.base ⁻¹' K) (ρ.val.base ⁻¹' E) :=
  ⟨v.first.full.le.trans (preimage_mono h.1),v.second.full.le.trans (preimage_mono h.2)⟩

end Above

end SharedOpen

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
