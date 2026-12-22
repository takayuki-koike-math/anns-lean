module

public import ANNS.ChapterIII.IntersectionIdealPower
public import ANNS.ChapterIII.EffectiveIdealPull
public import ANNS.ChapterIII.IntersectionPicard

/-! # ANNS III.2.143. Recovering the pullback order from the ideal in a one-dimensional regular stalk -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open IsLocalRing AnalyticGeometry.Codimension Principal
variable {x : R.space}

open Cartier Cartier.Twist Cartier.Pullback
variable (k : IsComplexManifold T) (b : PureDim T 1) (y : T.space)

theorem point_span :
    maximalIdeal (LocalRing T y) = Ideal.span {(equation k (point k b y)).germ y} :=
  (Dimension.point_ideal y).symm.trans (equation_span k (point k b y) y)

include k b in
theorem power_ne (n : ℕ) : maximalIdeal (LocalRing T y) ^ n ≠ ⊥ := by
  let _ := ((corollary_2_5 k).2 y).2.1
  rw [point_span k b y,Ideal.span_singleton_pow,ne_eq,Ideal.span_singleton_eq_bot]
  exact pow_ne_zero n (equation_ne k _ y)

include k b in
theorem power_inj {m n : ℕ} (he : maximalIdeal (LocalRing T y) ^ m =
    maximalIdeal (LocalRing T y) ^ n) : m = n := by
  let _ := ((corollary_2_5 k).2 y).2.1
  have hp := prime_at_point k b y
  rw [point_span k b y,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at he
  exact le_antisymm ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp he.dvd)
    ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp he.symm.dvd)

theorem effective_curve_power (E : Cartier.Divisor T) (he : Cartier.Effective E) :
    (ideal he).atPoint y = maximalIdeal (LocalRing T y) ^
      (CurveIndex.order k b (toWeil k E) y).toNat := by
  have hl := curve_power k ((effective_compare k E).mp he) b y
  have hi : ∀ D : Cartier.Divisor T, D = E → ∀ hd : Cartier.Effective D, ideal hd = ideal he := by
    rintro _ rfl _
    rfl
  exact (congrArg (fun J : DefiningIdeal T => J.atPoint y)
    (hi _ (ofWeil_toWeil k E) (effective k ((effective_compare k E).mp he)))).symm.trans hl

theorem read_power {E : Cartier.Divisor T} (he : Cartier.Effective E) {n : ℕ}
    (hs : (ideal he).atPoint y = maximalIdeal (LocalRing T y) ^ n) :
    CurveIndex.order k b (toWeil k E) y = (n : ℤ) := by
  have e := power_inj k b y ((effective_curve_power k b y E he).symm.trans hs)
  rw [← e]
  exact (Int.toNat_of_nonneg ((effective_compare k E).mp he _)).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection