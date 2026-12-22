module

public import ANNSUedaBridge.WideDiameter

/-! # ANNS III.3.11. The univalent wide-strip form of local analytic linearization. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CircleKAM
variable {θ ν : ℝ}

/-- Local theorem for a sufficiently wide strip, as in [P], A.1 (i).
One can prescribe the width ν of the univalent lift of the conjugacy. -/
theorem remark_3_11_wide (h : Irrational θ) (b : IsBrjuno θ) (p : 0 < ν) :
    ∃ R : ℝ, 0 < R ∧ ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (g : Circle → Circle),
      (V:CircleDeg1Lift).translationNumber = θ →
      DifferentiableOn ℂ F (strip R) → InjOn F (strip R) →
      (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
      (∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) →
      ∃ (k : Circle ≃ₜ Circle) (H : ℂ → ℂ),
        Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
        (∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z)) ∧
        Chart H ν (ν/32) (1/2) ∧ InjOn H (band ν) ∧
        (∀ x : ℝ, (k (point x):ℂ) = turn (H x)) ∧
        ∀ z ∈ band ν, F (H z) = H (z+θ) := by
  obtain ⟨ε,e,t⟩ := remark_3_11_local h b (by positivity : 0 < 2*ν)
  let r := wideWidth (2*ν) ε
  have v : 0 < r := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨r+1,by linarith,?_⟩
  intro V F g n a i u w
  have q := wide_restriction v (by linarith : r < r+1) n a i u
  obtain ⟨c,s⟩ := q.to_local (by positivity : 0 < 2*ν) e le_rfl
  have t' := t V F g n c u s w
  rw [show 2*ν/2 = ν by ring,show 2*ν/64 = ν/32 by ring] at t'
  exact t'

end
end ANNS.ChapterIII.Dynamics
