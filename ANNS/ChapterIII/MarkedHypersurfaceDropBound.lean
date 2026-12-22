module

public import ANNS.ChapterIII.MarkedHypersurfaceDropCompact

/-! # ANNS III.2.71–72. Compactness of all higher order loci and a bound on the multiplicities. -/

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

theorem FiniteIdeal.compact_locus (h : IsComplexManifold R) (hc : IsCompact W₀)
    (a : A.embed.val.base ⁻¹' locus A.ideal 2 ⊆ W₀) (hn : 2 ≤ n) :
    IsCompact (locus A.ideal n) := by
  apply (hc.image A.embed.val.base.hom.continuous).of_isClosed_subset
    (analytic_closed (analytic_locus h A.finite n))
  intro x hx
  have t := locus_anti A.ideal hn hx
  have p := (locus_one A.ideal).le (locus_anti A.ideal (by decide : 1 ≤ 2) t)
  obtain ⟨y,rfl⟩ := A.embed_range.ge p
  exact ⟨y,a (show y ∈ A.embed.val.base ⁻¹' locus A.ideal 2 from t),rfl⟩

theorem FiniteIdeal.bound_carrier (h : IsComplexManifold R)
    (v : Modules.Invertible A.ideal.asModule) (hc : IsCompact W₀)
    (a : A.embed.val.base ⁻¹' locus A.ideal 2 ⊆ W₀) :
    ∃ n, MaximalOrder A.ideal (n+1) := by
  have z := (nonzero_of_invertible v).dense h A.finite
  obtain ⟨n,t⟩ := bounded_near h A.finite (FiniteIdeal.compact_locus h hc a le_rfl)
    (fun x _ => stalk_ne_bot z (A.ideal.finite_iff.mp A.finite x))
  refine ⟨n,fun x hx => ?_⟩
  exact t (locus_anti A.ideal (by omega : 2 ≤ n+1+1) hx)
    (locus_anti A.ideal (Nat.le_succ _) hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
