module

public import ANNSUedaBridge.HermanSchwarzianVelocity

/-! # ANNS III.3.11. The first return has derivative one at the shortest base. -/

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
theorem FlatReturn.first_velocity (d : FlatReturn V H θ n x E u) :
    velocity V (delay θ n) x = 1 := by
  have p : IsLocalMin (offsetAt (lap V θ n)) x :=
    Eventually.of_forall d.minimum.choose_spec.least
  have e : HasDerivAt (offsetAt (lap V θ n)) (velocity V (delay θ n) x - 1) x :=
    (lap_deriv d.orbit.smooth θ n x).sub (hasDerivAt_id' x)
  exact sub_eq_zero.mp (e.deriv.symm.trans p.deriv_eq_zero)

theorem FlatReturn.first_near (d : FlatReturn V H θ n x E u) (r : u ≤ 1/2)
    (h : |a-x| ≤ 2*minLength V θ n x) :
    |velocity V (delay θ n) a - 1| ≤ 4*u := by
  have l := d.orbit.velocity_near (delay_mono d.arc.irr n) r h
  rwa [d.first_velocity,mul_one] at l

theorem lap_mvt (s : SmoothPair V) (θ : ℝ) (n : ℕ) (h : a < b) :
    ∃ y ∈ Ioo a b, (lap V θ n:CircleDeg1Lift) b - (lap V θ n:CircleDeg1Lift) a =
      velocity V (delay θ n) y * (b-a) := by
  obtain ⟨y,l,j⟩ := exists_hasDerivAt_eq_slope (lap V θ n:CircleDeg1Lift)
    (velocity V (delay θ n)) h (toOrderIso (lap V θ n)).continuous.continuousOn
    (fun z _ => lap_deriv s θ n z)
  exact ⟨y,l,((eq_div_iff (sub_pos.mpr h).ne').mp j).symm⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
