module

public import ANNSUedaBridge.HermanReverseStep

/-! # ANNS III.3.11. The forward iterate formula with the continued fraction digit. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
open CircleDeg1Lift

variable {T : ℝ ≃o ℝ}

theorem Normalizes.inverse_iterate (a : Normalizes V T) (n : ℕ) (x : ℝ) :
    T.symm (x+n) = ((V:CircleDeg1Lift)^n) (T.symm x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,← add_assoc,a.inverse,ih,pow_succ',CircleDeg1Lift.mul_apply]

def Normalizes.forward (a : Normalizes V T) (θ : ℝ) : CircleDeg1Liftˣ := reverseTime (a.next θ)

theorem Normalizes.forward_step (a : Normalizes V T) (θ : ℝ) : ForwardStep V (a.forward θ) θ := by
  rw [ForwardStep,forward,reverse_twice]
  exact ⟨T,a,rfl⟩

theorem Normalizes.forward_formula (a : Normalizes V T)
    (l : (n:ℤ) = ⌊θ⁻¹⌋) (x : ℝ) :
    (a.forward θ:CircleDeg1Lift) x = -T (((V:CircleDeg1Lift)^n) (T.symm (-x))-1) := by
  rw [forward,reverse_apply]
  congr 1
  apply (toOrderIso (a.next θ)).injective
  rw [coe_toOrderIso,units_apply_inv_apply,a.next_coord,sub_add_cancel,
    ← a.inverse_iterate,T.apply_symm_apply,← l, Int.cast_natCast,add_sub_cancel_right]

theorem Normalizes.forward_digit (a : Normalizes V T) (p : 0 < θ) (x : ℝ) :
    (a.forward θ:CircleDeg1Lift) x =
      -T (((V:CircleDeg1Lift)^⌊θ⁻¹⌋₊) (T.symm (-x))-1) :=
  a.forward_formula (Int.natCast_floor_eq_floor (inv_pos.mpr p).le) x

end Herman
end
end ANNS.ChapterIII.Dynamics
