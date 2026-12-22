module

public import ANNS.ChapterIII.MarkedHypersurfaceStrictCarrier

/-! # ANNS III.2.71–72. A permissible blow-up descends to a smooth-center blow-up of the reduced hypersurface. -/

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

open Reduction
open SurfaceDescent.Curve SurfaceDescent
open scoped ENat
variable {A B : FiniteIdeal R} {D E : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space} {K Z₀ : Set R.space}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
open Dimension
open PointPrincipal
open Components
open Branches

theorem strict_stage (h : IsComplexManifold R) (v : Modules.Invertible A.ideal.asModule)
    (b : Stage π Z) (hn : 0 < n) (w : MaximalOrder A.ideal n)
    (a : AlongCenter A.ideal Z n) (d : Dense (A.embed.val.base ⁻¹' Zᶜ)) :
    ∃ q : (A.up b a).carrierSpace ⟶ A.carrierSpace,
      q ≫ A.embed = (A.up b a).embed ≫ π ∧ Stage q (A.embed.val.base ⁻¹' Z) := by
  have z : Z ⊆ A.ideal.support :=
    (a.locus_subset b.smooth.1).trans ((locus_anti A.ideal hn).trans (locus_one _).le)
  have u := StrictBlowup.restrict_center b.over (RegularCenter.universal b)
    (vanishing R A.ideal.support).presentation A.embed_range (A.carrier_complex h)
      (A.carrier_reduced h) (analytic_support _ A.finite) z d
  rw [strict_at_maximum h v b hn w a] at u
  obtain ⟨q,e,m,t⟩ := u
  exact ⟨q,e,.universal m (Monomial.Separation.smooth_inside
    b.smooth (z.trans A.embed_range.ge)) t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
