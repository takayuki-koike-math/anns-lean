module

public import ANNS.ChapterIII.MarkedHypersurfaceStrictSupport
public import ANNS.ChapterIII.SeparationCenter

/-! # ANNS III.2.71–72. The canonical reduced space of the support and smoothness at order one. -/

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

namespace FiniteIdeal

/-- Reduced space of the nonunit locus, including for a nonreduced ideal. -/
abbrev carrierSpace (A : FiniteIdeal R) := (vanishing R A.ideal.support).object

abbrev embed (A : FiniteIdeal R) : A.carrierSpace ⟶ R :=
  (vanishing R A.ideal.support).inclusionMap

theorem embed_range (A : FiniteIdeal R) : range A.embed.val.base = A.ideal.support :=
  (vanishing R A.ideal.support).inclusion_range.trans
    (support_vanishing (analytic_support _ A.finite))

theorem carrier_complex (A : FiniteIdeal R) (h : IsComplexManifold R) :
    IsComplexSpace A.carrierSpace :=
  (Reduction.canonical (example_2_31_i h) (analytic_support _ A.finite)).2.1

theorem carrier_reduced (A : FiniteIdeal R) (h : IsComplexManifold R) :
    Reduced A.carrierSpace :=
  (Reduction.canonical (example_2_31_i h) (analytic_support _ A.finite)).2.2.1

theorem carrier_regular (A : FiniteIdeal R) (x : A.carrierSpace.space) :
    x ∈ regular A.carrierSpace ↔ ∃ k, SmoothLocus.At R A.ideal.support (A.embed.val.base x) k :=
  exists_congr fun _ => (SmoothLocus.at_iff (A := A.ideal.support) x).symm

theorem carrier_smooth (h : IsComplexManifold R) (w : Modules.Invertible A.ideal.asModule)
    (m : MaximalOrder A.ideal 1) : IsComplexManifold A.carrierSpace := by
  have v : SimpleEquation A := ⟨w,m⟩
  apply (manifold_iff_nonSingular (A.carrier_complex h)).mpr
  intro x
  exact (A.carrier_regular x).mpr ((v.smooth h).2 _ (A.embed_range.le ⟨x,rfl⟩))

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
