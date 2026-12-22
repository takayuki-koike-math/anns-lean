module

public import ANNS.ChapterIII.MarkedNearbyChart

/-! # ANNS III.2.71–72. Congruence on one local section is an open condition. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

theorem CongruentAt.section_near {J : DefiningIdeal T}
    (e : CongruentAt φ ψ y (J.atPoint y))
    (u : ψ.val.base y ∈ U) (s : Sections R.space U) :
    ∀ᶠ z in 𝓝 y, ∀ (v : φ.val.base z ∈ U) (w : ψ.val.base z ∈ U),
      Pullback.sharp φ z (germAt R v s) - Pullback.sharp ψ z (germAt R w s) ∈ J.atPoint z := by
  let V := pre φ U ⊓ pre ψ U
  have i : V ≤ pre φ U := inf_le_left
  have j : V ≤ pre ψ U := inf_le_right
  have hy : y ∈ V := ⟨show φ.val.base y ∈ U from e.point.symm ▸ u,u⟩
  let t := read φ i s - read ψ j s
  have b : germAt T hy t ∈ J.atPoint y := by
    have a := e.diff e.point rfl (germAt R u s)
    rw [pointMap_germ_eq,pointMap_self] at a
    dsimp only [t]
    rw [map_sub,germ_read,germ_read]
    exact a
  filter_upwards [StalkComparison.nearby J hy b] with z hz
  intro v w
  have a := hz ⟨v,w⟩
  dsimp only [t] at a
  rw [map_sub,germ_read,germ_read] at a
  exact a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
