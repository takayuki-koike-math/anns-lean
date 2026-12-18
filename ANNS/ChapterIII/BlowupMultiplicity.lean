module

public import ANNS.ChapterIII.BlowdownDivisor

/-! # ANNS III.2.70. Formula (166) for an effective divisor and any local equation, in every positive dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

open ANNS.ChapterIII.VanishingOrder IsLocalRing Twist Along
open scoped ENat

variable {E : Set T.space} {I : DefiningIdeal R} {L : Cartier.Divisor R} {F : Cartier.Divisor T}

open PointBlowup Principal LocalEquation Fractions

variable (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1)

theorem order_finite (hr : IsComplexManifold R) (hL : Effective L) (x : R.space) :
    pointOrder ((zeroFamily hL).germ x) ≠ ⊤ :=
  (pointOrder_top hr).not.mpr (ne_of_regular (zero_regular hL) x)

theorem point_formula (hL : Effective L) :
    pointTotal h hp (toWeil h L) = pointStrict h hp (toWeil h L) +
      ((pointOrder ((zeroFamily hL).germ x)).toNat : ℤ) • single (exceptional h hp) := by
  rw [← point_coefficient h hp hL]
  exact strict_add h (upstairs h hp) (blowdown_over h hp) _ (exceptional_fiber h hp) _

/-- ANNS (166). The local equation is arbitrary. Its order is finite by regularity. -/
theorem formula_166 (hL : Effective L) {a : Sections R.space U}
    (ha : Regular R a) (hd : Defines L (liftUnit ha)) (hx : x ∈ U) :
    pointOrder (germAt R hx a) ≠ ⊤ ∧
    pointTotal h hp (toWeil h L) = pointStrict h hp (toWeil h L) +
      ((pointOrder (germAt R hx a)).toNat : ℤ) • single (exceptional h hp) := by
  rw [← order_equation hL ha hd hx]
  exact ⟨order_finite h hL x,point_formula h hp hL⟩

def multiplicity {D : Weil.Divisor R} (hD : Weil.Effective D) (x : R.space) : ℕ :=
  (pointOrder ((zeroFamily (zero_ofWeil h D hD).choose).germ x)).toNat

theorem point_weil {D : Weil.Divisor R} (hD : Weil.Effective D) :
    pointTotal h hp D = pointStrict h hp D +
      (multiplicity h hD x : ℤ) • single (exceptional h hp) := by
  have he := point_formula h hp (zero_ofWeil h D hD).choose
  rw [toWeil_ofWeil] at he
  exact he

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
