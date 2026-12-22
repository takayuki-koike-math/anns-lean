module

public import ANNS.ChapterIII.MarkedFactor

/-! # ANNS III.2.71–72. Support of a factorization, including the zero exponent -/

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

theorem Divisible.support (h : Divisible I J n) (hn : 0 < n) : J.support ⊆ I.support := by
  intro p hp
  apply I.mem_support.mpr
  intro he
  apply J.mem_support.mp hp
  exact top_unique (he.ge.trans ((h p).trans (Ideal.pow_le_self (by omega))))

theorem Factors.subset (e : Factors I J n F) : F.support ⊆ I.support := by
  intro p hp
  apply I.mem_support.mpr
  intro he
  apply F.mem_support.mp hp
  exact top_unique (he.ge.trans ((e p).le.trans Ideal.mul_le_right))

theorem Factors.off (e : Factors I J n F) (hx : x ∉ J.support) : I.atPoint x = F.atPoint x := by
  rw [e x,J.off_support hx,← Ideal.one_eq_top,one_pow,one_mul]

theorem Factors.support (e : Factors I J n F) (hn : 0 < n) :
    I.support = J.support ∪ F.support := by
  refine Subset.antisymm ?_ (union_subset (e.divisible.support hn) e.subset)
  intro p hp
  by_cases he : p ∈ J.support
  · exact Or.inl he
  exact Or.inr (F.mem_support.mpr (fun h => I.mem_support.mp hp ((e.off he).trans h)))

theorem Factors.zero (e : Factors I J 0 F) : I = F := by
  apply DefiningIdeal.ext_stalk
  intro x
  rw [e x,pow_zero,one_mul]

theorem Factors.units (e : Factors I J n F) (hJ : Modules.Invertible J.asModule) : F.support = ∅ ↔
    ∀ x, I.atPoint x = J.atPoint x ^ n := by
  constructor
  · intro h x
    rw [e x,unit_of_empty h,unit_at,← Ideal.one_eq_top,mul_one]
  intro h
  have b : Factors I J n (unitIdeal R) := by
    intro x
    rw [h x,unit_at,← Ideal.one_eq_top,mul_one]
  rw [← e.unique hJ,b.unique hJ,unit_support]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
