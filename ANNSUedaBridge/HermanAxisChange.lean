module

public import ANNSUedaBridge.HermanAxisAngles

/-! # ANNS III.3.11. Changing two normalized real coordinates by unit translation. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
variable {P Q : ℝ ≃o ℝ}

theorem Normalizes.change_unit (h : Normalizes V P) (k : Normalizes (rigid 1) Q) :
    Normalizes V (P.trans Q.symm) := by
  refine ⟨fun x => (k.inv _).comp (h.hol x),fun x => (h.inv _).comp (k.hol x),?_⟩
  intro x
  change Q.symm (P ((V:CircleDeg1Lift) x)) = Q.symm (P x) + 1
  rw [h.move,k.inverse,rigid_apply,add_comm]

theorem Normalizes.unit_next (h : Normalizes V P) (l : 1 < A) (x : ℝ) :
    (h.next A : CircleDeg1Lift) x = P (P.symm x + 1) := by
  have q : ⌊A⁻¹⌋ = (0:ℤ) := Int.floor_eq_zero_iff.mpr
    ⟨(inv_pos.mpr (zero_lt_one.trans l)).le,inv_lt_one_of_one_lt₀ l⟩
  rw [h.next_apply,q,Int.cast_zero,sub_zero]

theorem Normalizes.unit_number (h : Normalizes V P) (l : 1 < A)
    (b : (V:CircleDeg1Lift).translationNumber = A) :
    (h.next A : CircleDeg1Lift).translationNumber = A⁻¹ :=
  h.quotient_number b (zero_lt_one.trans l) (h.unit_next l)
end Herman
end
end ANNS.ChapterIII.Dynamics
