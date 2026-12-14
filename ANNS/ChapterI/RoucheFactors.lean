module

public import ANNS.ChapterI.RouchePerturbation

/-! # Exercise I.1(ii). A linear factor counts its zero exactly once inside the disk. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.RootContinuity.Rouche

open Filter Topology Complex Metric Polynomial
open scoped BigOperators
variable {n : ℕ}

def point (a : ℂ) (r : ℝ) (t : ℝ) : ℂ := a + r*phase t
theorem point_cont (a : ℂ) (r : ℝ) : Continuous (point a r) :=
  continuous_const.add (continuous_const.mul phase_continuous)

theorem point_mem (a : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) : point a r t ∈ sphere a r := by
  simp [point,phase_norm,abs_of_pos hr]

theorem factor (a z : ℂ) {r : ℝ} (hr : 0 < r) (h : z ∉ sphere a r) :
    HasTurns (fun t ↦ point a r t-z) (if dist z a < r then 1 else 0) := by
  have hc : Continuous (fun t ↦ point a r t-z) := (point_cont a r).sub continuous_const
  have he : point a r 1-z=point a r 0-z := by simp [point,phase_period]
  have hd : ‖a-z‖=dist z a := by rw [dist_comm,dist_eq_norm]
  split
  next hi =>
    have h₀ : HasTurns (fun t ↦ (r:ℂ)*phase t) 1 :=
      (constant_turns (ofReal_ne_zero.mpr hr.ne')).mul phase_turns
    apply h₀.perturb (continuous_const.mul phase_continuous) hc (by simp [phase_period]) he
    intro t
    rw [show point a r t-z-r*phase t=a-z by unfold point; ring,hd,norm_mul,phase_norm,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_one]
    exact hi
  next ho =>
    have h' := lt_of_le_of_ne (le_of_not_gt ho) (Ne.symm (show dist z a ≠ r from h))
    have hw : a-z ≠ 0 := norm_pos_iff.mp (hd.symm ▸ hr.trans h')
    apply (constant_turns hw).perturb continuous_const hc rfl he
    intro t
    rw [show point a r t-z-(a-z)=r*phase t by unfold point; ring,hd,norm_mul,phase_norm,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_one]
    exact h'

theorem prod_turns {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (m : ι → ℕ)
    (h : ∀ i,HasTurns (f i) (m i)) :
    HasTurns (fun t ↦ ∏ i ∈ s,f i t) (∑ i ∈ s,m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_turns one_ne_zero
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (h a).mul ih

end ANNS.RootContinuity.Rouche
