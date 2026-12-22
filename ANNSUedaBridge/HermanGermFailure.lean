module

public import ANNSUedaBridge.HermanGermQuotient
public import ANNSUedaBridge.HermanGlobal

/-! # ANNS III.3.11. Restoring an integral translate of a non-linearizable lift. -/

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
def RealObstruction (θ : ℝ) :=
  ∃ T : CircleDeg1Liftˣ, SmoothPair T ∧ (T:CircleDeg1Lift).translationNumber = θ ∧
    ¬ RotationConjugate T θ

theorem RealObstruction.add_integer (p : RealObstruction θ) (m : ℤ) :
    RealObstruction (m+θ) := by
  obtain ⟨T,s,t,e⟩ := p
  exact ⟨rigid m * T,(rigid_smooth _).mul s,(change_number _ _).trans (by rw [t]),
    fun c => e (remove_integer m c)⟩

theorem RealObstruction.restore (p : RealObstruction (Int.fract θ)) : RealObstruction θ := by
  have c := p.add_integer ⌊θ⌋
  rwa [add_comm,Int.fract_add_floor] at c

theorem RealObstruction.inverse (p : RealObstruction θ) (l : 1 < θ) :
    RealObstruction θ⁻¹ := by
  obtain ⟨T,s,t,e⟩ := p
  have w := zero_lt_one.trans l
  obtain ⟨ι,a⟩ := s.normalize (by rw [t]; exact w)
  have j : Int.fract θ⁻¹ = θ⁻¹ := Int.fract_eq_self.mpr ⟨by positivity,inv_lt_one_of_one_lt₀ l⟩
  have v := a.iff_conjugate w
  rw [j] at v
  refine ⟨a.next θ,⟨a.next_hol _,a.next_inv _⟩,a.quotient_number t w ?_,fun b => e (v.mp b)⟩
  intro x
  rw [a.next_apply,Int.floor_eq_zero_iff.mpr ⟨by positivity,inv_lt_one_of_one_lt₀ l⟩,
    Int.cast_zero,sub_zero]
end Herman
end
end ANNS.ChapterIII.Dynamics
