module

public import ANNSUedaBridge.HermanGermNormal
public import ANNSUedaBridge.HermanCycleLocal

/-! # ANNS III.3.11. The translation number on exchange of the two generators. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
variable {T W : CircleDeg1Liftˣ} {b₁ b₂ : ℝ → ℝ} {δ : ℝ}
open CircleKAM CircleDeg1Lift Renormalization
variable {D θ α : ℝ} {ι : ℝ ≃o ℝ} {n : ℕ}
theorem Normalizes.quotient_number (a : Normalizes T ι)
    (n : (T:CircleDeg1Lift).translationNumber = θ) (p : 0 < θ)
    (r : ∀ x : ℝ, (W:CircleDeg1Lift) x = ι (ι.symm x + 1)) :
    (W:CircleDeg1Lift).translationNumber = θ⁻¹ := by
  obtain ⟨H,b⟩ := units_semiconj_of_translationNumber_eq (f₁:=T) (f₂:=rigid θ)
    (n.trans (translationNumber_translate _).symm)
  have c (x) : H ((T:CircleDeg1Lift) x) = H x + θ :=
    (b x).trans ((rigid_apply θ _).trans (add_comm _ _))
  let f := fun x => H (ι.symm x) / θ
  have j : Monotone f := fun _ _ l =>
    div_le_div_of_nonneg_right (H.monotone (ι.symm.monotone l)) p.le
  have q (x : ℝ) : f (x+1) = f x + 1 := by
    unfold f
    rw [a.inverse,c,add_div,div_self p.ne']
  let K : CircleDeg1Lift := ⟨⟨f,j⟩,q⟩
  have t : Semiconj K (W:CircleDeg1Lift) (rigid θ⁻¹ : CircleDeg1Lift) := by
    intro x
    rw [r,rigid_apply]
    change H (ι.symm (ι (ι.symm x + 1))) / θ = θ⁻¹ + H (ι.symm x) / θ
    rw [ι.symm_apply_apply,H.map_add_one,add_div,one_div,add_comm]
  exact (translationNumber_eq_of_semiconj t).trans (translationNumber_translate _)
end Herman
end
end ANNS.ChapterIII.Dynamics
