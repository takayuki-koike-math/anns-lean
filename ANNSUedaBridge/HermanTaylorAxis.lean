module

public import ANNSUedaBridge.HermanTaylorCubic

/-! # ANNS III.3.11. Real derivatives agree with the complex derivatives on the axis. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r d K C : ℝ}
theorem axis_derivative (a : ∀ x : ℝ, AnalyticAt ℂ F x)
    {f : ℝ → ℝ} (b : ∀ x : ℝ, DifferentiableAt ℝ f x)
    (e : ∀ x : ℝ, F x = (f x:ℂ)) (x : ℝ) :
    deriv F (x:ℂ) = ((deriv f x:ℝ):ℂ) := by
  have l := (a x).differentiableAt.hasDerivAt.comp_ofReal
  have u := (b x).hasDerivAt.ofReal_comp
  rw [show (fun t : ℝ => F t) = fun t => (f t:ℂ) from funext e] at l
  exact l.unique u

theorem BandLift.first (a : BandLift V F r) (p : SmoothPair V) (x : ℝ) :
    deriv F x = ((deriv (V:CircleDeg1Lift) x:ℝ):ℂ) :=
  axis_derivative (fun _ => a.hol _ (real_mem a.pos.le _)) p.differentiable a.axis x

theorem BandLift.second (a : BandLift V F r) (p : SmoothPair V) (x : ℝ) :
    deriv (deriv F) x = ((deriv (deriv (V:CircleDeg1Lift)) x:ℝ):ℂ) :=
  axis_derivative (fun _ => (a.hol _ (real_mem a.pos.le _)).deriv)
    (fun t => (p.positiveAnalytic.hol t).deriv.differentiableAt) (a.first p) x

theorem SmoothPair.lower_deriv (p : SmoothPair V) :
    ∃ s, 0 < s ∧ ∀ x, s ≤ deriv (V:CircleDeg1Lift) x := by
  obtain ⟨x,h⟩ := min_turn _ (deriv_turn V) (p.contDiff.continuous_deriv (by norm_num))
  exact ⟨_,p.pos x,h⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
