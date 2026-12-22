module

public import ANNSUedaBridge.WeldingLiftSpeed

/-! # ANNS III.3.11. A positive complex tangential derivative gives an increasing real lift. -/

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
namespace Welding
open Complex CircleKAM Herman _root_.ANNS.ChapterIII.Dynamics.Collar
open scoped ContDiff
variable {θ c x y r : ℝ} {k l u v F G H : ℂ → ℂ} {f : ℝ → ℝ} {d z w : ℂ}
  {g h : Circle ≃ₜ Circle} {T V : CircleDeg1Liftˣ}
theorem Diffeo.speed (p : Diffeo k l) (e : ∀ t, proj (f t) = p.homeo (proj t))
    (a : DifferentiableAt ℝ f x) : 0 < deriv f x := by
  obtain ⟨r,d,h,q,v⟩ := p.pos _ (projected_mem x)
  have j := q.scomp_hasDerivAt x (projected_id x) projected_mem
  have m : projectedPath ∘ f = k ∘ projectedPath := by
    ext1 t
    rw [comp_apply,comp_apply,projectedPath,e,p.coe]
    rfl
  have b := projected_deriv a
  rw [← m] at j
  have u := b.unique j
  rw [smul_eq_mul,mul_right_comm (projectedPath x) tangentFactor d,v,
    show k (projectedPath x) = projectedPath (f x) from congrArg (fun z : Circle => (z:ℂ))
      (e x).symm] at u
  have same : ((deriv f x:ℝ):ℂ) = (r:ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero
      (show projectedPath (f x) ≠ 0 from Circle.coe_ne_zero _) tangent_nonzero)
    linear_combination u
  rwa [ofReal_injective same]
end Welding
end
end ANNS.ChapterIII.Dynamics
