module

public import ANNSUedaBridge.HermanStripUnramified

/-! # ANNS III.3.11. Analytic inverse and conjugacy from a positive derivative. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}
variable {f : ℝ → ℝ} {U : CircleDeg1Lift}

theorem MeanLimit.to_conjugacy (a : MeanLimit (V:CircleDeg1Lift) f)
    (p : ∀ x, 0 < deriv f x) :
    RotationConjugate V (V:CircleDeg1Lift).translationNumber := by
  have b : Bijective a.lift := ⟨(strictMono_of_deriv_pos p).injective,
    a.lift.continuous_iff_surjective.mp a.diff.continuous⟩
  let L := (isUnit_iff_bijective.mpr b).unit
  have u (x : ℝ) : f ((↑L⁻¹:CircleDeg1Lift) x) = x := units_apply_inv_apply L x
  have v (x : ℝ) : (↑L⁻¹:CircleDeg1Lift) (f x) = x := units_inv_apply_apply L x
  refine ⟨L⁻¹,?_,by rw [inv_inv]; exact a.smooth,?_⟩
  · intro x _
    let g := (↑L⁻¹:CircleDeg1Lift)
    have c : AnalyticAt ℝ (g ∘ f) (g x) := by
      rw [show (g:ℝ → ℝ) ∘ f = id from funext v]
      exact analyticAt_id
    have y := (analyticAt_comp_iff_of_deriv_ne_zero (a.smooth _ (mem_univ (g x)))
      (p _).ne').mp c
    change AnalyticAt ℝ g (f (g x)) at y
    rw [show f (g x) = x from u x] at y
    exact y
  intro x
  apply (strictMono_of_deriv_pos p).injective
  rw [a.factor,u,u]

theorem MeanLimit.linearizes (a : MeanLimit (V:CircleDeg1Lift) f)
    (h : Irrational (V:CircleDeg1Lift).translationNumber)
    (d : Differentiable ℝ (V:CircleDeg1Lift)) :
    RotationConjugate V (V:CircleDeg1Lift).translationNumber :=
  a.to_conjugacy (a.positive h d)

end Herman
end
end ANNS.ChapterIII.Dynamics
