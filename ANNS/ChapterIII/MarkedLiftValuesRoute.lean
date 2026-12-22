module

public import ANNS.ChapterIII.MarkedLiftValuesDown

/-! # ANNS III.2.71–72. Preservation of dense inverse images and regular equations by a finite sequence. -/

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

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
    {z : S.space} {f f' : S ⟶ T} {Q₀ : Ideal (LocalRing S z)}

theorem Route.preimage_dense (r : Route π k) (u : Dense K) : Dense (π.val.base ⁻¹' K) := by
  induction r with
  | chart i => exact dense_open i u
  | blow b => exact b.over.dense_preimage u
  | comp _ _ ih il => exact il (ih u)

theorem Route.full_pull (r : Route π k) (h : IsComplexManifold R) : Pullback.Full π := by
  induction r with
  | chart i => exact Pullback.full_open i
  | blow b => exact b.over.full (RegularCenter.manifold h b)
  | comp r s ih il => exact (il (r.manifold h)).comp (ih h)

theorem Route.regular_parameter (r : Route φ k) (h : IsComplexManifold R)
    [LocallyRingedSpace.IsOpenImmersion a₀.val]
    (e : φ.val.base y = a₀.val.base p₁) (j : Fin m) :
    chartTuple φ y a₀ p₁ e j ∈ nonZeroDivisors (LocalRing T y) := by
  have t : chartGerm a₀ (a₀.val.base p₁) ⟨p₁,trivial,rfl⟩ j ∈
      nonZeroDivisors (LocalRing R (a₀.val.base p₁)) := by
    have b : (openStalk a₀ p₁) (chartGerm a₀ (a₀.val.base p₁) ⟨p₁,trivial,rfl⟩ j)
        ∈ nonZeroDivisors (LocalRing (model Ω) p₁) := by
      change Pullback.sharp a₀ p₁ _ ∈ _
      rw [chart_read]
      exact variable_regular _ _
    simpa only [RingEquiv.symm_apply_apply] using
      Fractions.regular_map (openStalk a₀ p₁).symm b
  have g : ∀ (w : R.space) (d : φ.val.base y = w) (s : LocalRing R w),
      s ∈ nonZeroDivisors (LocalRing R w) →
        pointMap φ y d s ∈ nonZeroDivisors (LocalRing T y) := by
    rintro _ rfl _ hv
    exact r.full_pull h y hv
  exact g _ e _ t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
