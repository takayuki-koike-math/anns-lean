module

public import ANNS.ChapterIII.MarkedResidualZero

/-! # ANNS III.2.71–72. Cancelling exact residual order along a common smooth centre -/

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

theorem product_locus (v : x ∈ locus A.ideal n) (e : x ∈ locus B.ideal m) :
    x ∈ locus (A*B).ideal (n+m) := by
  change (A*B).atPoint x ≤ _ ^ (n+m)
  rw [FiniteIdeal.mul_at,pow_add]
  exact mul_le_mul' v e

theorem product_order_iff (g : IsComplexManifold R) (e : HasOrder (B.atPoint x) m) :
    x ∈ locus (A*B).ideal (n+m) ↔ x ∈ locus A.ideal n := by
  refine ⟨fun v => ?_,fun h => product_locus h e.bound⟩
  by_contra t
  have a : A.atPoint x ≠ ⊥ := fun he => t (show A.atPoint x ≤ _ ^ n from he.le.trans bot_le)
  have := ((corollary_2_5 g).2 x).1
  obtain ⟨k,w⟩ := has_order a
  have r : k < n := lt_of_not_ge (fun h => t (w.bound.trans (Ideal.pow_le_pow_right h)))
  have u := order_mul g w e
  apply u.sharp
  rw [← FiniteIdeal.mul_at]
  exact locus_anti _ (show k+m+1 ≤ n+m by omega) v

theorem ResidualBound.inter (a : ResidualBound (M*B) (n+m) B m)
    (g : IsComplexManifold R) :
    locus (M*B).ideal (n+m) ∩ locus B.ideal m = locus M.ideal n ∩ locus B.ideal m := by
  ext x
  exact ⟨fun h => ⟨(product_order_iff g (a.exact h.1 h.2)).mp h.1,h.2⟩,
    fun h => ⟨product_locus h.1 h.2,h.2⟩⟩

theorem ResidualBound.factor (v : ResidualBound (M*B) (n+m) B m)
    (g : IsComplexManifold R) (z : Smooth R Z)
    (a : AlongCenter (M*B).ideal Z (n+m)) (e : AlongCenter B.ideal Z m) :
    AlongCenter M.ideal Z n := by
  rw [centre_iff g M.finite z]
  intro x hx
  exact ((v.inter g).le ⟨a.locus_subset z.1 hx,e.locus_subset z.1 hx⟩).1

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
