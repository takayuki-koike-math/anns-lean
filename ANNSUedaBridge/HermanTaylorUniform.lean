module

public import ANNSUedaBridge.HermanTaylorPart

/-! # ANNS III.3.11. A single radius and a cubic bound for every point of the real axis. -/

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
theorem SmoothPair.nonlinearity_bound (p : SmoothPair V) :
    ∃ B, 0 < B ∧ ∀ x, |nonlinearity (V:CircleDeg1Lift) x| ≤ B := by
  have h : Continuous (nonlinearity (V:CircleDeg1Lift)) :=
    continuous_iff_continuousAt.mpr fun x => (p.positiveAnalytic.reg x).continuousAt
  obtain ⟨y,q⟩ := periodic_max (f:=fun x => |nonlinearity (V:CircleDeg1Lift) x|)
    (fun x => congrArg abs (nonlinearity_period V x)) h.abs
  exact ⟨|nonlinearity (V:CircleDeg1Lift) y| + 1,by positivity,fun x => by linarith [q x]⟩

theorem BandLift.taylor (a : BandLift V F r) (p : SmoothPair V) :
    ∃ K, TaylorControl V F r K := by
  obtain ⟨s,hs,b⟩ := p.lower_deriv
  obtain ⟨N,q,o⟩ := p.nonlinearity_bound
  obtain ⟨M,_,v⟩ := a.oscillation
  let B := 2*(2*(M/r)/r)/r
  let K := max N (B/s)
  have l : 0 < K := q.trans_le (le_max_left _ _)
  refine ⟨K,a,p,l,fun x => (o x).trans (le_max_left _ _),fun x h t => ?_⟩
  have j := third_bound ((a.disk_hol x).mono ball_subset_closedBall) (v x) t
  rw [← a.normal_form p,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (p.pos x)] at j
  have u : B ≤ deriv (V:CircleDeg1Lift) x * K := by
    have i : B/s ≤ K := le_max_right _ _
    exact ((div_le_iff₀ hs).mp i).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (b x) l.le)
  apply le_of_mul_le_mul_left _ (p.pos x)
  rw [← mul_assoc]
  exact j.trans (mul_le_mul_of_nonneg_right u (by positivity))

theorem SmoothPair.taylor (p : SmoothPair V) : ∃ F r K, TaylorControl V F r K := by
  obtain ⟨r,F,a⟩ := exists_band p.1
  exact ⟨F,r,a.taylor p⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
