module

public import ANNS.ChapterIII.MarkedAdaptedContinue

/-! # ANNS III.2.71–72. Concatenating adapted resolutions while retaining simultaneous transforms. -/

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

theorem bind (u : AdaptedResolution Z A n K) (g : IsComplexManifold R)
    (z : Labelled R Z) (hc : IsCompact K)
    (d : Dominates A n B m) (v : Continue g Z A n B m K) :
    AdaptedResolution Z B m K := by
  induction u with
  | finish a => exact Continue.finish v z hc a
  | @shrink R T Z K A n i hi e _ ih =>
    have f := Route.chart_follow A n i
    have p := Route.chart_follow B m i
    have w : Continue ((Route.chart i).manifold g) ((Route.chart i).boundary g Z)
        (A.pull i) n (B.pull i) m (i.val.base ⁻¹' K) := Continue.next v f p
    rw [Route.boundary_chart] at w
    exact shrink i e (ih _ (z.pull i) (compact_preimage_open i e hc) (Dominates.tail d f p) w)
  | @blow R T Z K W A n π b a w _ ih =>
    have f := Route.blow_follow b a
    obtain ⟨D,⟨t,rfl⟩,_⟩ := d f
    have p := Route.blow_follow b t
    have l : Continue ((Route.blow b).manifold g) ((Route.blow b).boundary g Z)
        (A.up b a) n (B.up b t) m (π.val.base ⁻¹' K) := Continue.next v f p
    rw [Route.boundary_blow] at l
    exact blow b t w (ih _ (z.next b w) (b.over.proper.isCompact_preimage hc)
      (Dominates.tail d f p) l)

end AdaptedResolution

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
