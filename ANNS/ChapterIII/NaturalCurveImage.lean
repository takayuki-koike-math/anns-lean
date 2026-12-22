module

public import ANNS.ChapterIII.NaturalCurve

/-! # ANNS III.2.71–72. Every proper analytic part has discrete inverse image in the parameter line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

theorem image (u : ∀ x, AnalyticAt ℂ φ x) : Set.range (ν u) = singular (surface φ) := by
  ext p
  rw [singular_iff u]
  constructor
  · rintro ⟨t,rfl⟩
    rw [value]
    exact ⟨rfl,mul_pow _ _ _⟩
  rintro ⟨h,k⟩
  obtain ⟨a,ha⟩ := Ramification.Square.onto (point p 0)
  change a^2 = point p 0 at ha
  rw [← ha,← mul_pow] at k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp k with v|v
  · refine ⟨a,point_inj ?_⟩
    rw [value,curve,← v,ha,← h,triple_eta]
  refine ⟨-a,point_inj ?_⟩
  rw [value,curve,neg_sq,neg_mul,← v,ha,← h,triple_eta]

theorem on_curve (u : ∀ x, AnalyticAt ℂ φ x) (a : ℂ) : ν u a ∈ singular (surface φ) :=
  (image u).le ⟨a,rfl⟩

theorem pull_discrete (u : ∀ x, AnalyticAt ℂ φ x)
    {D : Set (surface φ).space} (d : Thin (surface φ) D) (a : ℂ) :
    ∀ᶠ w in 𝓝[≠] a, ν u w ∉ D := by
  have t : Atlas.line.AnalyticIn univ (ν u ⁻¹' D) :=
    Atlas.analyticIn_univ.mpr ((atlas_iff Atlas.line).mp
      (AnalyticGeometry.analytic_preimage d.analytic (param u)))
  apply PlaneAnalytic.no_accumulation t isPreconnected_univ _ (mem_univ a)
  intro h
  apply d.misses
  rw [← image u]
  exact range_subset_iff.mpr (fun z => h (mem_univ z))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
