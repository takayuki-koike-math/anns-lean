module

public import ANNS.ChapterIII.MarkedHypersurfaceBlow

/-! # ANNS III.2.71–72. Lift every stage of a coefficient resolution including the contact boundary. -/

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

variable {W₁ W₂ V₂ : Set S.space} {f : M.ideal.object ⟶ S} {u : T ⟶ S}
    {U₂ : Set T.space} {s₁ : S ⟶ R}

theorem AdaptedResolution.contact_lift (v : AdaptedResolution W P m V₂)
    (z : Labelled S W) : ContactLift S W P m V₂ := by
  induction v with
  | finish e => exact ContactLift.finish e
  | shrink i e _ ih => exact ContactLift.shrink i e (ih (z.pull i))
  | blow b a w _ ih => exact ContactLift.blow b a z w (ih (z.next b w))

theorem CoefficientTransform.lift_adapted [Fintype ι] (c : CoefficientTransform A n M C)
    (u : Boundary (augmented M.ideal.support ℱ))
    (v : AdaptedResolution (M.ideal.inclusionMap.val.base ⁻¹' selected ℱ Finset.univ)
      (C.pull M.ideal.inclusionMap) (factorial (n+1)) (M.ideal.inclusionMap.val.base ⁻¹' K)) :
    AdaptedResolution (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K := by
  let i := 𝟙 M.ideal.object
  let _ : LocallyRingedSpace.IsOpenImmersion i.val := iso_open (Iso.refl _)
  exact v.contact_lift (Labelled.on_hypersurface u c.equation) i rfl c u
    (FiniteIdeal.pull_id _).symm Subset.rfl Subset.rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
