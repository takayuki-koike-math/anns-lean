module

public import ANNS.ChapterIII.MarkedReparamManifold

/-! # ANNS III.2.71–72. Matching two systems of parameters while preserving an infinitesimal neighborhood. -/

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

/-- Two analytic parametrizations identifying two systems of regular parameters. -/
structure Matching (s t : Fin (n+1) → LocalRing R x) where
  space : LocRingSpC
  left : space ⟶ R
  right : space ⟶ R
  center : space.space
  lOpen : LocallyRingedSpace.IsOpenImmersion left.val
  rOpen : LocallyRingedSpace.IsOpenImmersion right.val
  lPoint : left.val.base center = x
  rPoint : right.val.base center = x
  match_coord : ∀ j, pointMap left center lPoint (s j) = pointMap right center rPoint (t j)

attribute [local instance] Matching.lOpen Matching.rOpen

theorem match_parameters (h : IsComplexManifold R) (d : ModeledAt R x (n+1))
    (u : maximalIdeal (LocalRing R x) = Ideal.span (range s₀))
    (v : maximalIdeal (LocalRing R x) = Ideal.span (range t₀)) :
    Nonempty (Matching s₀ t₀) := by
  obtain ⟨D,hd,a⟩ := parametrize h d s₀ u
  obtain ⟨E,he,b⟩ := parametrize h d t₀ v
  let o : (D ⊓ E : Opens (H (n+1))) := ⟨0,hd,he⟩
  obtain ⟨i,hi,p,w⟩ := a _ o rfl inf_le_left
  obtain ⟨j,hj,q,z⟩ := b _ o rfl inf_le_right
  exact ⟨⟨model (D ⊓ E),i,j,o,hi,hj,p,q,fun l => (w l).trans (z l).symm⟩⟩

theorem Matching.congruent (c : Matching s₀ t₀) (h : IsComplexManifold R)
    (u : maximalIdeal (LocalRing R x) = Ideal.span (range s₀))
    (A : FiniteIdeal R) (w : ∀ j, t₀ j - s₀ j ∈ A.atPoint x) :
    CongruentAt c.left c.right c.center ((A.pull c.right).atPoint c.center) := by
  apply CongruentAt.parameters (OpenRestriction.manifold c.left h) c.lPoint c.rPoint s₀ u
  intro i
  rw [c.match_coord,← map_sub,← pointMap_ideal _ _ c.rPoint A]
  exact Ideal.mem_map_of_mem _ (w i)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
