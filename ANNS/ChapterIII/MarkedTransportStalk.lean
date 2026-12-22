module

public import ANNS.ChapterIII.MarkedTransportMap

/-! # ANNS III.2.71–72. Maps of stalks with a prescribed image point. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}

def pointMap (φ : T ⟶ R) (y : T.space) (e : φ.val.base y = x) :
    LocalRing R x →+* LocalRing T y := by
  subst x
  exact Pullback.sharp φ y

theorem pointMap_self (φ : T ⟶ R) (y : T.space) :
    pointMap φ y rfl = Pullback.sharp φ y := rfl

theorem pointMap_constant (φ : T ⟶ R) (y : T.space) (e : φ.val.base y = x) (z : ℂ) :
    pointMap φ y e (constants R x z) = constants T y z := by
  subst x
  exact compatible φ y z

theorem pointMap_bijective (φ : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion φ.val]
    (y : T.space) (e : φ.val.base y = x) : Function.Bijective (pointMap φ y e) := by
  subst x
  exact (openStalk φ y).bijective

theorem pointMap_ideal (φ : T ⟶ R) (y : T.space) (e : φ.val.base y = x)
    (A : FiniteIdeal R) : Ideal.map (pointMap φ y e) (A.atPoint x) = (A.pull φ).atPoint y := by
  subst x
  exact (A.pull_at φ y).symm

theorem pointMap_germ (φ : T ⟶ R) (y : T.space) (e : φ.val.base y = x)
    (hx : x ∈ U) (a : Sections R.space U) :
    pointMap φ y e (germAt R hx a) =
      germAt T (show y ∈ pre φ U from show φ.val.base y ∈ U from e.symm ▸ hx) (read φ le_rfl a) := by
  subst x
  exact (germ_read (φ := φ) (Z := pre φ U) le_rfl a (show y ∈ pre φ U from hx)).symm

theorem pointMap_comp (ρ : S ⟶ T) (φ : T ⟶ R) (z : S.space)
    (a : ρ.val.base z = y) (b : φ.val.base y = x) :
    pointMap (ρ ≫ φ) z ((congrArg φ.val.base a).trans b) =
      (pointMap ρ z a).comp (pointMap φ y b) := by
  subst x y
  exact sharp_comp ρ φ z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
