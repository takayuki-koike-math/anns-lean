module

public import ANNS.ChapterIII.SyncSharedCharts

/-! # ANNS III.2.71–72. Transport of the open comparison through full squares -/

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

namespace SharedOpen

theorem FitsIn.left (v : w.Above π (𝟙 S)) (h : w.FitsIn K E) :
    v.upper.FitsIn (π.val.base ⁻¹' K) E := v.fits h

theorem FitsIn.right (v : w.Above (𝟙 R) ρ) (h : w.FitsIn K E) :
    v.upper.FitsIn K (ρ.val.base ⁻¹' E) := v.fits h

namespace Above

theorem carry (v : w.Above π ρ) (e : a.relates w.left w.right) :
    (a.carry π ρ).relates v.upper.left v.upper.right := by
  change a.relates (v.first.lift ≫ π) (v.second.lift ≫ ρ)
  rw [v.first.comm,v.second.comm]
  exact a.precomp e _

theorem carry_left (v : w.Above π (𝟙 S)) (e : a.relates w.left w.right) :
    (a.left π).relates v.upper.left v.upper.right := by
  have t := v.carry e
  rwa [Pairs.carry,Pairs.right_id] at t

theorem carry_right (v : w.Above (𝟙 R) ρ) (e : a.relates w.left w.right) :
    (a.right ρ).relates v.upper.left v.upper.right := by
  have t := v.carry e
  rwa [Pairs.carry,Pairs.left_id] at t

def appendLeft (v : w.Above π (𝟙 S)) (u : v.upper.Above τ ρ) :
    w.Above (τ ≫ π) ρ where
  top := u.top
  down := u.down ≫ v.down
  first := v.first.compose u.first
  second := {
    lift := u.second.lift
    immersion := u.second.immersion
    comm := by
      have h : u.second.lift ≫ (ρ ≫ 𝟙 S) = (u.down ≫ v.down) ≫ w.right :=
        (v.second.compose u.second).comm
      rw [Category.comp_id] at h
      exact h
    full := (v.second.compose u.second).full }

def appendRight (v : w.Above (𝟙 R) ρ) (u : v.upper.Above π θ) :
    w.Above π (θ ≫ ρ) :=
  (v.flip.appendLeft u.flip).flip

def both (v : w.Above π (𝟙 S)) (u : v.upper.Above (𝟙 T) ρ) : w.Above π ρ where
  top := u.top
  down := u.down ≫ v.down
  first := {
    lift := u.first.lift
    immersion := u.first.immersion
    comm := by
      have h : u.first.lift ≫ (𝟙 T ≫ π) = (u.down ≫ v.down) ≫ w.left :=
        (v.first.compose u.first).comm
      rw [Category.id_comp] at h
      exact h
    full := (v.first.compose u.first).full }
  second := (v.appendLeft u).second

end Above

end SharedOpen

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
