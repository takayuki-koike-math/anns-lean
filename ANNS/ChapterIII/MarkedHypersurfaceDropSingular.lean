module

public import ANNS.ChapterIII.MarkedHypersurfaceDropInduction

/-! # ANNS III.2.71–72. The top strata of a reduced hypersurface lie inside its singular locus. -/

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

variable {W₀ : Set A.carrierSpace.space} {X₀ : Set D.carrierSpace.space}
open Monomial.Separation

theorem FiniteIdeal.smooth_carrier (h : IsComplexManifold R)
    (v : Modules.Invertible A.ideal.asModule)
    (u : AnalyticSubset A.carrierSpace W₀) (d : Dense W₀ᶜ) (hc : IsCompact W₀)
    (a : A.embed.val.base ⁻¹' locus A.ideal 2 ⊆ W₀) :
    ∃ (S : LocRingSpC) (q : S ⟶ A.carrierSpace) (k : ℕ), IsComplexManifold S ∧
      Steps q W₀ k := by
  obtain ⟨n,t⟩ := bound_carrier h v hc a
  exact t.smooth_carrier h v u d hc a

theorem FiniteIdeal.double_singular (h : Hypersurface R A.ideal.support)
    (v : vanishing R A.ideal.support = A.ideal) :
    A.embed.val.base ⁻¹' locus A.ideal 2 ⊆ singular A.carrierSpace := by
  intro p hp e
  have t := Along.not_in_square h (SmoothLocus.regularPart_iff.mpr
    ((A.carrier_regular p).mp e))
  rw [v] at t
  exact t hp

theorem FiniteIdeal.smooth_steps (h : Hypersurface R A.ideal.support)
    (v : vanishing R A.ideal.support = A.ideal) (hc : IsCompact (singular A.carrierSpace)) :
    ∃ (S : LocRingSpC) (q : S ⟶ A.carrierSpace) (k : ℕ), IsComplexManifold S ∧
      Steps q (singular A.carrierSpace) k := by
  have t := A.carrier_complex h.1
  have u : Modules.Invertible A.ideal.asModule := v ▸ invertible_hypersurface h
  exact FiniteIdeal.smooth_carrier h.1 u (SingularLocus.analytic t)
    (dense_outside t (A.carrier_reduced h.1)) hc (FiniteIdeal.double_singular h v)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
