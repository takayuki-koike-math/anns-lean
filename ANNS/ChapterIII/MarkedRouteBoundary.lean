module

public import ANNS.ChapterIII.MarkedDivisorSimultaneous

/-! # ANNS III.2.71–72. Inverse image of the old support together with all exceptional hypersurfaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

theorem FiniteIdeal.support_mul (A B : FiniteIdeal R) :
    (A*B).ideal.support = A.ideal.support ∪ B.ideal.support :=
  (show Factors (A*B).ideal A.ideal 1 B.ideal from
    fun y => by rw [pow_one]; exact FiniteIdeal.mul_at _ _ _).support (by decide)

theorem FiniteIdeal.support_pull (A : FiniteIdeal R) (π : T ⟶ R) :
    (A.pull π).ideal.support = π.val.base ⁻¹' A.ideal.support := extend_support _ _

theorem FiniteIdeal.support_one (R : LocRingSpC) :
    (1 : FiniteIdeal R).ideal.support = ∅ :=
  (locus_one _).symm.trans ((FiniteIdeal.one_iff _).mpr rfl)

namespace Route

/-- The inverse image of a set together with all exceptional hypersurfaces,
including those arising at intermediate stages. -/
def boundary (r : Route π k) (h : IsComplexManifold R) (Z : Set R.space) : Set T.space :=
  π.val.base ⁻¹' Z ∪ (r.exceptionalProduct h).ideal.support

theorem boundary_chart (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    (chart i).boundary h Z = i.val.base ⁻¹' Z := by
  rw [boundary,exceptional_chart,FiniteIdeal.support_one,union_empty]

theorem boundary_blow (b : Stage π Z) (W : Set R.space) :
    (blow b).boundary h W = π.val.base ⁻¹' (W ∪ Z) := by
  rw [boundary,exceptional_blow,exceptional_support b,preimage_union]

theorem boundary_comp (r : Route π k) (s : Route ρ d) (Z : Set R.space) :
    (r.comp s).boundary h Z = s.boundary (r.manifold h) (r.boundary h Z) := by
  rw [boundary,boundary,boundary,exceptional_comp,FiniteIdeal.support_mul,
    FiniteIdeal.support_pull,preimage_union,union_assoc]
  rfl

theorem boundary_square [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Square i q π) {t : Route q k}
    (e : t.exceptionalProduct (OpenRestriction.manifold i h) =
      (r.exceptionalProduct h).pull a.lift) :
    t.boundary (OpenRestriction.manifold i h) (i.val.base ⁻¹' Z) =
      a.lift.val.base ⁻¹' r.boundary h Z := by
  rw [boundary,boundary,e,FiniteIdeal.support_pull,preimage_union]
  ext y
  change (i.val.base (q.val.base y) ∈ Z ∨ _) ↔ (π.val.base (a.lift.val.base y) ∈ Z ∨ _)
  rw [a.point y]

end Route

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
