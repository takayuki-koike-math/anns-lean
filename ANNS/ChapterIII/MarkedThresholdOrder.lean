module

public import ANNS.ChapterIII.MarkedThresholdSchedule
public import ANNS.ChapterIII.MarkedSurfaceMaximum
public import ANNS.ChapterIII.MonomialSystemOne

/-! # ANNS III.2.71–72. Exact order of a monomial at a point of a labelled normal crossing divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}

theorem order_unit (R : LocRingSpC) (x : R.space) :
    HasOrder (1 : Ideal (LocalRing R x)) 0 := by
  refine ⟨by rw [pow_zero],?_⟩
  rw [pow_one,Ideal.one_eq_top]
  exact fun h => (maximalIdeal.isMaximal _).ne_top (top_unique h)

theorem order_branch (h : Boundary D) (x : R.space) (i : ι) :
    HasOrder (branch D x i) (if x ∈ D i then 1 else 0) := by
  by_cases hx : x ∈ D i
  · rw [ite_eq_left hx]
    have b := h.one i
    have v : Codimension.Hypersurface R (D i) := ⟨h.manifold,b.1.1,b.2⟩
    refine ⟨?_,Along.not_in_square v (SmoothLocus.regularPart_iff.mpr (b.1.2 x hx))⟩
    rw [pow_one]
    exact le_maximalIdeal (fun e => h.unit_iff.mp e hx)
  rw [ite_eq_right hx,h.unit_iff.mpr hx,← Ideal.one_eq_top]
  exact order_unit _ _

theorem order_product (h : Boundary D) (x : R.space) (u : ι → ℕ) (C : Finset ι) :
    HasOrder (∏ i ∈ C, branch D x i ^ u i) (∑ i ∈ C, if x ∈ D i then u i else 0) := by
  induction C using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact order_unit R x
  | @insert i C hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    apply order_mul h.manifold _ ih
    have w := order_pow h.manifold (order_branch h x i) (u i)
    by_cases hx : x ∈ D i <;> simpa [hx] using w

variable [Fintype ι]

def active (D : ι → Set R.space) (x : R.space) : Finset ι :=
  Finset.univ.filter (fun i => x ∈ D i)

theorem active_eq (D : ι → Set R.space) (x : R.space) : (active D x : Set ι) = Monomial.through D x := by
  ext i
  simp [active,Monomial.through]

theorem order_term (h : Boundary D) (x : R.space) (u : ι → ℕ) :
    HasOrder (term D x u) (∑ i ∈ active D x, u i) := by
  rw [active,Finset.sum_filter]
  exact order_product h x u _

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
