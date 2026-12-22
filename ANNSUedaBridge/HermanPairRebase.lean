module

public import ANNSUedaBridge.HermanTaylorOrbits

/-! # ANNS III.3.11. Simultaneous translation of the base of a pair of return maps. -/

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
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem SmoothPair.mul (p : SmoothPair P) (q : SmoothPair Q) : SmoothPair (P*Q) := by
  constructor
  · rw [Units.val_mul]
    exact fun _ _ => (p.1 _ (mem_univ _)).comp (q.1 _ (mem_univ _))
  rw [mul_inv_rev,Units.val_mul]
  exact fun _ _ => (q.2 _ (mem_univ _)).comp (p.2 _ (mem_univ _))

theorem rigid_smooth (x : ℝ) : SmoothPair (rigid x) := by
  constructor
  · change AnalyticOnNhd ℝ (fun y : ℝ => x+y) univ
    exact fun _ _ => analyticAt_const.add analyticAt_id
  change AnalyticOnNhd ℝ (fun y : ℝ => -x+y) univ
  exact fun _ _ => analyticAt_const.add analyticAt_id

theorem SmoothPair.lap (p : SmoothPair V) (θ : ℝ) (n : ℕ) :
    SmoothPair (Herman.lap V θ n) := by
  have l : SmoothPair (V^(delay θ n)) := by simpa using p.power (delay θ n:ℤ)
  exact (rigid_smooth _).mul l

def rebase (P : CircleDeg1Liftˣ) (x : ℝ) := rigid (-x) * (P * rigid x)

theorem rebase_apply (P : CircleDeg1Liftˣ) (x a : ℝ) :
    (rebase P x:CircleDeg1Lift) a = (P:CircleDeg1Lift) (x+a) - x := by
  rw [rebase,Units.val_mul,mul_apply,rigid_apply,Units.val_mul,mul_apply,rigid_apply]
  abel

theorem SmoothPair.rebase (p : SmoothPair P) (x : ℝ) : SmoothPair (Herman.rebase P x) :=
  (rigid_smooth _).mul (p.mul (rigid_smooth _))
end Herman
end
end ANNS.ChapterIII.Dynamics
