module

public import ANNS.ChapterIII.MarkedCommonBoundary

/-! # ANNS III.2.71–72. Local changes of a hypersurface preserving ideals and the labelled boundary. -/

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

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

/-- A local isomorphism matching a pair of hypersurfaces, preserving three ideals and
the labelled boundary, inducing the identity on the subspace defined by D. -/
structure EquationChange (A C D M N : FiniteIdeal R) (ℱ : ι → Set R.space) (x : R.space) where
  space : LocRingSpC
  left : space ⟶ R
  right : space ⟶ R
  center : space.space
  lOpen : LocallyRingedSpace.IsOpenImmersion left.val
  rOpen : LocallyRingedSpace.IsOpenImmersion right.val
  lPoint : left.val.base center = x
  rPoint : right.val.base center = x
  first : A.pull left = A.pull right
  coeff : C.pull left = C.pull right
  last : D.pull left = D.pull right
  equation : M.pull left = N.pull right
  labels : inverse left ℱ = inverse right ℱ
  fixed : AgreeOn left right (D.pull right)

theorem equal_on_image (i : S ⟶ R) (v : ∀ z ∈ range i.val.base, A.atPoint z = B.atPoint z) :
    A.pull i = B.pull i := by
  apply FiniteIdeal.ext
  intro z
  rw [FiniteIdeal.pull_at,FiniteIdeal.pull_at,v _ ⟨z,rfl⟩]

theorem equal_on_chart (φ ψ : T ⟶ R) (i : S ⟶ T) (A B : FiniteIdeal R)
    (e : ∀ z ∈ range i.val.base, (A.pull φ).atPoint z = (B.pull ψ).atPoint z) :
    A.pull (i ≫ φ) = B.pull (i ≫ ψ) := by
  rw [FiniteIdeal.pull_comp,FiniteIdeal.pull_comp]
  exact equal_on_image i e

theorem labels_on_chart (φ ψ : T ⟶ R) (i : S ⟶ T) (b : Boundary ℱ)
    (v : ∀ z ∈ range i.val.base, ∀ j,
      ((Labels.idealOf b j).pull φ).atPoint z = ((Labels.idealOf b j).pull ψ).atPoint z) :
    inverse (i ≫ φ) ℱ = inverse (i ≫ ψ) ℱ := by
  funext j
  have h := equal_on_chart φ ψ i _ _ (fun z hz => v z hz j)
  have e := congrArg (fun B : FiniteIdeal S => B.ideal.support) h
  rw [FiniteIdeal.support_pull,FiniteIdeal.support_pull,Labels.support] at e
  exact e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
