module

public import ANNSUedaBridge.StabilityReturnMap

/-! # ANNS III.3.11. Return to the original coordinate and the original derivative. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

theorem Disc.transport (a : Disc α r h) (hs : 0 < s) (lt : s < r)
    (ht : 0 < t) (m : Safe h r s (β:ℂ))
    (w : Linearizing (perturb h r s β) (rot β) g)
    (b : AnalyticOnNhd ℂ g (ball 0 (t/s))) (i : MapsTo g (ball 0 (t/s)) (ball 0 1)) :
    Available β t := by
  let L := fun z : ℂ => z / (s:ℂ)
  let F := h ∘ Welding.scale s
  have c : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have l : MapsTo L (ball 0 t) (ball 0 (t/s)) := by
    intro z hz
    rw [mem_ball_zero_iff]
    unfold L
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le]
    exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hz) hs
  have e : L 0 = 0 := zero_div _
  have v : AnalyticOnNhd ℂ F (ball 0 1) := by
    intro z hz
    exact (a.hol _ (unit_small hs lt (ball_subset_closedBall hz))).comp
      (f:=Welding.scale s) (by unfold Welding.scale;fun_prop)
  have y : AnalyticOnNhd ℂ (F ∘ g ∘ L) (ball 0 t) := by
    intro z hz
    have q : AnalyticAt ℂ L z := by unfold L; simp only [div_eq_mul_inv];fun_prop
    exact (v _ (i (l hz))).comp (f:=g ∘ L) ((b _ (l hz)).comp q)
  refine ⟨F ∘ g ∘ L,ht,⟨y _ (mem_ball_self ht),?_,?_,?_⟩,y⟩
  · simp [F,L,Welding.scale,w.zero,a.lin.zero]
  · have d : HasDerivAt L (1/(s:ℂ)) 0 := (hasDerivAt_id' (0:ℂ)).div_const _
    have j : HasDerivAt g 1 (L 0) := by
      rw [e,← w.first]; exact w.analytic.hasStrictDerivAt.hasDerivAt
    have u : HasDerivAt F (s:ℂ) ((g ∘ L) 0) := by
      rw [comp_apply,e,w.zero,← scale_first s a.lin]
      exact (v _ (mem_ball_self zero_lt_one)).hasStrictDerivAt.hasDerivAt
    rw [(u.comp 0 (j.comp 0 d)).deriv]
    field_simp
  have d : Tendsto L (𝓝 0) (𝓝 0) := by
    have p : Continuous L := by unfold L;fun_prop
    simpa only [e] using (p.continuousAt (x:=0)).tendsto
  filter_upwards [ball_mem_nhds (0:ℂ) ht,d.eventually w.equation] with z hz hz'
  change Quadratic.family β (F (g (L z))) = F (g (L (rot β*z)))
  rw [← show F (perturb h r s β (g (L z))) = Quadratic.family β (F (g (L z)))
      from a.lifts hs m (ball_subset_closedBall (i (l hz))),hz']
  congr 2
  unfold L
  ring

end Stability
end
end ANNS.ChapterIII.Dynamics
