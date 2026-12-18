module

public import Oka.TraceContinuityBound

/-! Cofinality is tested on radicals in the base stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRadical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceContinuity
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Thickening S B}
variable {P : Ideals S} {p : Y} {U : Opens Y} {I : Type}
variable (p : Y) (D : Thickening S B) (b : Atlas B) {Q : Ideals S} (l : Local P) (t : Local Q)

include b
theorem refines_iff :
    Refines D p P Q ↔ P p ≤ IdealFamily.radical D Q p := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.noetherian D b p
  constructor
  · intro h x hx
    obtain ⟨m,t⟩ := h 1
    rw [TraceStability.power_one] at t
    exact ⟨m,t (Ideal.pow_mem_pow hx m)⟩
  intro h n
  obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (show P p ≤ (Q p).radical from h) (P p).fg_of_isNoetherianRing
  refine ⟨m*n,?_⟩
  change (P p)^(m*n) ≤ (Q p)^n
  rw [pow_mul]
  exact Ideal.pow_right_mono hm n

theorem radical_iff :
    Refines D p P Q ↔ IdealFamily.radical D P p ≤ IdealFamily.radical D Q p := by
  let _ := StalkRing.ring D p
  rw [refines_iff p D b]
  change P p ≤ (Q p).radical ↔ (P p).radical ≤ (Q p).radical
  exact ⟨fun h => (Ideal.radical_mono h).trans (le_of_eq (Ideal.radical_idem _)),
    fun h => Ideal.le_radical.trans h⟩
end Oka.Grauert.TraceRadical
