module

public import ANNS.ChapterIII.DivisorPullExistence
public import ANNS.ChapterIII.DivisorTransition

/-! # ANNS III.2.70. Clearing denominators for the transition function of two local equations -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Pullback

variable {D E : Divisor R} {φ : T ⟶ R} {F G : Divisor T} {y : T.space} {Z : Opens T.space}

open Twist

variable {a b : Sections R.space U} {c d : Sections R.space V}
    {ha : Regular R a} {hb : Regular R b} {hc : Regular R c} {hd : Regular R d}

private theorem clear {G : Type} [CommGroup G] (a b c d : G) :
    (a / b / (c / d)) * (c * b) = a * d := by
  rw [div_mul_eq_mul_div,div_eq_iff_eq_mul,mul_comm c b,← mul_assoc,div_mul_cancel,
    mul_assoc a d, mul_comm d,div_mul_cancel]

theorem cross (A : Defines D (liftUnit ha / liftUnit hb))
    (B : Defines D (liftUnit hc / liftUnit hd)) (i : W ≤ U) (j : W ≤ V) :
    (Eqn.change A B i j).val * (cut j c * cut i b) = cut i a * cut j d := by
  have he : holUnits R W (Eqn.change A B i j) *
      (resUnit j (liftUnit hc) * resUnit i (liftUnit hb)) =
       resUnit i (liftUnit ha) * resUnit j (liftUnit hd) := by
    rw [Eqn.ratio,map_div,map_div]
    exact clear _ _ _ _
  rw [lift_cut,lift_cut,lift_cut,lift_cut] at he
  apply incl_injective R W
  simp only [map_mul]
  exact congrArg Units.val he

theorem cross_unique (A : Defines D (liftUnit ha / liftUnit hb))
    (B : Defines D (liftUnit hc / liftUnit hd)) (i : W ≤ U) (j : W ≤ V)
    {s : Sections R.space W} (he : s * (cut j c * cut i b) = cut i a * cut j d) :
    (Eqn.change A B i j).val = s := by
  have hk := (unit_incl _).mpr (regular_mul (hc.cut_section j) (hb.cut_section i))
  apply incl_injective R W
  apply hk.mul_left_inj.mp
  rw [← map_mul,← map_mul,he,cross A B i j]

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
