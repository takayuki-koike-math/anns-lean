module

public import ANNSUedaBridge.HermanReturnMap

/-! # ANNS III.3.11. III.3.3 computes the new translation number in the real coordinate. -/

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
open Renormalization CircleKAM CircleDeg1Lift
variable {θ x y t r C : ℝ} {n m k : ℕ} {V L W : CircleDeg1Liftˣ}
  {A : ℝ ≃o ℝ} {B : ℝ → ℝ}

theorem Normalizes.number (a : Normalizes V A)
    (n : (V:CircleDeg1Lift).translationNumber = θ) (h : Irrational θ) (p : 0 < θ) :
    (a.next θ : CircleDeg1Lift).translationNumber = Int.fract θ⁻¹ := by
  obtain ⟨H,_,_,_,c⟩ := real_semiconjugacy (f:=V) (n.symm ▸ h)
  rw [n] at c
  let f := fun x => H (A.symm x) / θ
  have j : Monotone f := fun _ _ l =>
    div_le_div_of_nonneg_right (H.monotone (A.symm.monotone l)) p.le
  have q (x : ℝ) : f (x+1) = f x + 1 := by
    unfold f
    rw [a.inverse,c,add_div,div_self p.ne']
  let K : CircleDeg1Lift := ⟨⟨f,j⟩,q⟩
  have t : Semiconj K (a.next θ : CircleDeg1Lift)
      (translate (Multiplicative.ofAdd (Int.fract θ⁻¹)) : CircleDeg1Lift) := by
    intro x
    rw [a.next_apply,map_sub_int,translate_apply]
    change H (A.symm (A (A.symm x + 1))) / θ - _ = _ + H (A.symm x) / θ
    rw [A.symm_apply_apply,H.map_add_one,add_div,one_div,Int.fract]
    ring
  exact (translationNumber_eq_of_semiconj t).trans (translationNumber_translate _)

theorem Normalizes.gauss (a : Normalizes V A) (h : Irrational θ)
    (v : (V:CircleDeg1Lift).translationNumber = alpha θ n) :
    (a.next (alpha θ n) : CircleDeg1Lift).translationNumber = alpha θ (n+1) := by
  rw [a.number v (irrational h _) (alpha_pos h _),alpha_succ]

end Herman
end
end ANNS.ChapterIII.Dynamics
