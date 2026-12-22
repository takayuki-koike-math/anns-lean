module

public import ANNSUedaBridge.NewtonCorrection
public import ANNSUedaBridge.TransferCauchy

/-! # ANNS III.3.13(i). Injectivity and image of a small correction. -/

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
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

/-- A change of the coordinate in which the old map acts. -/
def change (u : ℂ → ℂ) (z : ℂ) := z + u z

def inverse (u : ℂ → ℂ) (s : ℝ) := invFunOn (change u) (closedBall 0 s)

structure Near (u : ℂ → ℂ) (s d M : ℝ) : Prop where
  pos : 0 < d
  small : M ≤ d/2
  hol : AnalyticOnNhd ℂ u (closedBall 0 (s+d))
  size : ∀ z ∈ closedBall (0:ℂ) (s+d), ‖u z‖ ≤ M

theorem Near.inside (a : Near u s d M) : closedBall (0:ℂ) s ⊆ closedBall 0 (s+d) :=
  closedBall_subset_closedBall (le_add_of_nonneg_right a.pos.le)

theorem Near.reg (a : Near u s d M) (hz : z ∈ closedBall 0 s) : AnalyticAt ℂ (change u) z :=
  analyticAt_id.add (a.hol z (a.inside hz))

theorem Near.lipschitz (a : Near u s d M) (hz : z ∈ closedBall 0 s) (hw : w ∈ closedBall 0 s) :
    ‖u z-u w‖ ≤ M/d * ‖z-w‖ :=
  (convex_closedBall (0:ℂ) _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (a.hol x (a.inside hx)).differentiableAt)
    (fun _ hx => Transfer.buffer a.hol a.size a.pos (add_comm d s).le hx) hw hz

theorem Near.half (a : Near u s d M) : M/d ≤ 1/2 :=
  (div_le_iff₀ a.pos).mpr (by linarith [a.small])

theorem Near.nonsingular (a : Near u s d M) (hz : z ∈ closedBall 0 s) :
    deriv (change u) z ≠ 0 := by
  intro e
  have b := (Transfer.buffer a.hol a.size a.pos (add_comm d s).le hz).trans a.half
  have h := ((hasDerivAt_id' z).add (a.hol z (a.inside hz)).differentiableAt.hasDerivAt).deriv
  change deriv (change u) z = _ at h
  rw [show deriv u z = -1 by linear_combination e - h] at b
  norm_num at b

theorem Near.approx (a : Near u s d M) :
    ApproximatesLinearOn (change u) ((ContinuousLinearEquiv.refl ℂ ℂ) : ℂ →L[ℂ] ℂ)
      (closedBall 0 s) (1/2) := by
  intro v hv w hw
  change ‖v+u v-(w+u w)-(v-w)‖ ≤ _
  rw [show v+u v-(w+u w)-(v-w) = u v-u w by abel]
  simpa using (a.lipschitz hv hw).trans (mul_le_mul_of_nonneg_right a.half (norm_nonneg _))

open scoped NNReal

theorem Near.inj (a : Near u s d M) : InjOn (change u) (closedBall 0 s) := by
  apply a.approx.injOn
  right
  change (1/2:ℝ≥0) < ‖ContinuousLinearMap.id ℂ ℂ‖₊⁻¹
  norm_num

theorem Near.image (a : Near u s d M) (hz : z ∈ closedBall 0 (s-2*d)) :
    z ∈ change u '' closedBall (0:ℂ) s := by
  have sub : closedBall z d ⊆ closedBall 0 s := by
    apply closedBall_subset_closedBall'
    linarith [mem_closedBall.mp hz,a.pos]
  let L := ContinuousLinearEquiv.refl ℂ ℂ
  have h := a.approx.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse
    (b := z) (ε := d) a.pos.le sub
  apply image_mono sub
  apply h
  rw [mem_closedBall]
  change dist z (change u z) ≤ ((↑‖ContinuousLinearMap.id ℂ ℂ‖₊ : ℝ)⁻¹ - ↑(1/2:ℝ≥0)) * d
  have t := (a.size z (a.inside (sub (mem_closedBall_self a.pos.le)))).trans a.small
  rw [dist_eq_norm,change,show z-(z+u z) = -u z by abel,norm_neg]
  norm_num
  linarith

end Newton
end
end ANNS.ChapterIII.Dynamics
