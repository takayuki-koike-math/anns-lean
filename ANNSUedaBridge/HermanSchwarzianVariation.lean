module

public import ANNSUedaBridge.HermanSchwarzianReturns

/-! # ANNS III.3.11. From small nonlinearities to logarithmic distortion. -/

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
variable {f g : ℝ → ℝ} {K : ℝ}
theorem log_velocity (s : SmoothPair V) (i : ℕ) (a : ℝ) :
    HasDerivAt (fun y => Real.log (velocity V i y))
      (nonlinearity (V:CircleDeg1Lift)^[i] a) a :=
  ((s.iterate i).hol a).deriv.differentiableAt.hasDerivAt.log (s.velocity_pos _ _).ne'

theorem FlatOrbit.log_bound (d : FlatOrbit V k t E u) (l : j ≤ k) (a b : ℝ) :
    |Real.log (velocity V j a) - Real.log (velocity V j b)| ≤ (u/t)*|a-b| := by
  let f := fun y => Real.log (velocity V j y)
  have p (x : ℝ) : DifferentiableAt ℝ f x := (log_velocity d.smooth j x).differentiableAt
  have q (x : ℝ) : ‖deriv f x‖ ≤ u/t := by
    rw [Real.norm_eq_abs,le_div_iff₀ d.pos,mul_comm]
    change t * |deriv (fun y => Real.log (velocity V j y)) x| ≤ u
    rw [(log_velocity d.smooth j x).deriv]
    have e := d.flat j l x
    rwa [bend,abs_mul,abs_of_pos d.pos] at e
  have r := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => p x) (fun x _ => q x) (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs] using r
end Herman
end
end ANNS.ChapterIII.Dynamics
