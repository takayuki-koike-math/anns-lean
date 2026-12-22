module

public import ANNS.ChapterIII.MarkedAdaptedResolution

/-! # ANNS III.2.71–72. Realizing a finite adapted sequence on a single neighborhood. -/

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

namespace AdaptedResolution

theorem labelled (u : AdaptedResolution Z A n K) :
    ∀ {ι : Type} [Fintype ι] {ℱ : ι → Set R.space} (h : Boundary ℱ),
      selected ℱ Finset.univ ⊆ Z → CleanNear h.manifold (selected ℱ Finset.univ) A n K := by
  induction u with
  | finish t =>
    intro ι _ ℱ h _
    exact (Clean.start (h.simple _) t).near
  | shrink i e _ ih =>
    intro ι _ ℱ h w
    apply CleanNear.descend i e
    rw [← selected_inverse]
    exact ih (h.restrict i) (preimage_mono w)
  | @blow R T Z K W A n π b a v _ ih =>
    intro ι _ ℱ h w
    apply CleanNear.prepend (r := Route.blow b) True.intro (Route.blow_follow b a)
    rw [Route.boundary_blow,← h.selected_after]
    apply ih (h.adapted (v h w) b)
    rw [h.selected_after]
    exact preimage_mono (union_subset_union w Subset.rfl)

theorem clean (u : AdaptedResolution Z A n K) (g : IsComplexManifold R) :
    CleanNear g ∅ A n K := by
  have e : selected (fun _ : Empty => (∅ : Set R.space)) Finset.univ = ∅ := by
    ext x; simp [selected]
  have v := u.labelled (Monomial.empty_boundary g) (e.le.trans (empty_subset _))
  rwa [e] at v

theorem log (u : AdaptedResolution Z A 1 K) (g : IsComplexManifold R) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict A.ideal U) π :=
  (u.clean g).log

end AdaptedResolution

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
