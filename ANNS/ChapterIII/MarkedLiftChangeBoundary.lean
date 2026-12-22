module

public import ANNS.ChapterIII.MarkedLiftValuesCenters

/-! # ANNS III.2.71–72. Comparing strict transforms, labelled boundaries and exceptional ideals by inverse images. -/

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
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}
attribute [local instance] EquationChange.lOpen EquationChange.rOpen

variable [hf : LocallyRingedSpace.IsOpenImmersion f.val]
    [hg : LocallyRingedSpace.IsOpenImmersion f'.val]

theorem same_strict (v : (f ≫ π).val.base ⁻¹' Z = (f' ≫ π).val.base ⁻¹' Z)
    (w : (f ≫ π).val.base ⁻¹' K = (f' ≫ π).val.base ⁻¹' K) :
    f.val.base ⁻¹' strict π Z K = f'.val.base ⁻¹' strict π Z K := by
  have h₁ : IsOpenMap f.val.base := hf.base_open.isOpenMap
  have h₂ : IsOpenMap f'.val.base := hg.base_open.isOpenMap
  rw [strict,h₁.preimage_closure_eq_closure_preimage
    f.val.base.hom.continuous,h₂.preimage_closure_eq_closure_preimage
    f'.val.base.hom.continuous]
  change closure ((f ≫ π).val.base ⁻¹' (K \ Z)) = closure ((f' ≫ π).val.base ⁻¹' (K \ Z))
  rw [preimage_sdiff,preimage_sdiff,v,w]

theorem same_after (v : (f ≫ π).val.base ⁻¹' Z = (f' ≫ π).val.base ⁻¹' Z)
    (w : inverse (f ≫ π) ℱ = inverse (f' ≫ π) ℱ) :
    inverse f (after π ℱ Z) = inverse f' (after π ℱ Z) := by
  funext i
  cases i with
  | none => exact v
  | some i => exact same_strict v (congrFun w i)

theorem same_exceptional (h : IsComplexManifold R) (b : Stage π Z)
    (v : (f ≫ π).val.base ⁻¹' Z = (f' ≫ π).val.base ⁻¹' Z) :
    ((Route.blow b).exceptionalProduct h).pull f =
      ((Route.blow b).exceptionalProduct h).pull f' := by
  apply FiniteIdeal.ext
  intro z
  change (extendIdeal f (exceptional π Z)).atPoint z = (extendIdeal f' (exceptional π Z)).atPoint z
  rw [exceptional_reduced b h,IdentityGluing.vanishing_pull,IdentityGluing.vanishing_pull]
  exact congrArg (fun V : Set S.space => (vanishing S V).atPoint z) v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
