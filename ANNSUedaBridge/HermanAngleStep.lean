module

public import ANNSUedaBridge.HermanAngleCentral

/-! # ANNS III.3.11. Quantitative angular change of a central unit step. -/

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
theorem Spacious.angle_step (a : Spacious A d r) (i : z ∈ band 3)
    (e : ‖w-z-1‖ ≤ 1/10000) :
    ‖discAngle A d w - (discAngle A d z + (A⁻¹:ℝ))‖ ≤ 1/100 := by
  obtain ⟨j,h⟩ := small_step i e
  have b := a.relative_angle j (band_mono (by norm_num) i)
  have t := b.trans (mul_le_mul a.angular_small h (norm_nonneg _) (by norm_num))
  have q : ‖(w-z-1)/(A:ℂ)‖ ≤ 1/10000 := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos a.pos]
    exact (div_le_self (norm_nonneg _) a.long.le).trans e
  rw [ofReal_inv,show discAngle A d w - (discAngle A d z+(A:ℂ)⁻¹) =
    (discAngle A d w-discAngle A d z-(w-z)/A) + (w-z-1)/A by
      rw [sub_div (w-z) 1,one_div]
      abel]
  exact (norm_add_le _ _).trans ((add_le_add t q).trans (by norm_num))
end Herman
end
end ANNS.ChapterIII.Dynamics
