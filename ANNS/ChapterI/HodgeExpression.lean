module

public import ANNS.ChapterI.HodgeLocality

/-! # Products of symbols computed in the canonical multi-index representation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials

open scoped ComplexConjugate
variable {n r s q m l : ℕ} {U K : Set (Chart n)} {x : Chart n}

namespace Op

variable {P : Op n m} {f g : Chart n → ℂ}


theorem compose_expression (hU : IsOpen U) (h : P.Smooth U)
    {T : (Chart n → ℂ) → Chart n → ℂ} {S : Chart n → Chart n → ℂ}
    (ht : Expression U l T S) :
    Expression U (l+m) (fun f ↦ P.act (T f)) (fun y ξ ↦ P.principal y ξ * S y ξ) := by
  induction P generalizing l T S with
  | coeff a => exact ht.mul h
  | dir i => exact ht.derivative hU i
  | lower hlt P ih =>
    apply ((ih h ht).raise hU (Nat.add_lt_add_left hlt l)).congr (fun _ _ _ _ ↦ rfl)
    intro y _ ξ
    simp [principal]
  | plus P Q ih il =>
    apply ((ih h.1 ht).add (il h.2 ht)).congr (fun _ _ _ _ ↦ rfl)
    exact fun _ _ _ ↦ (add_mul _ _ _).symm
  | comp P Q ih il =>
    rw [← Nat.add_assoc]
    apply (ih h.1 (il h.2 ht)).congr (fun _ _ _ _ ↦ rfl)
    exact fun _ _ _ ↦ (mul_assoc _ _ _).symm
  | total R ih =>
    apply (Expression.sum Finset.univ (fun i ↦ ih i (h i) ht)).congr (fun _ _ _ _ ↦ rfl)
    exact fun _ _ _ ↦ (Finset.sum_mul _ _ _).symm

theorem expression (hU : IsOpen U) (h : P.Smooth U) :
    Expression U m P.act P.principal := by
  have hi : Expression U 0 (fun f ↦ f) (fun _ _ ↦ 1) := by
    apply (Expression.atom hU [] le_rfl (a := fun _ ↦ 1) contDiffOn_const).congr
    · intro f _ y _
      exact one_mul _
    · intro y _ ξ
      simp [topWord]
  simpa only [Nat.zero_add,mul_one] using compose_expression hU h hi

end Op

end ANNS.Hodge
