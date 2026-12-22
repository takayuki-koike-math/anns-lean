module

public import ANNSUedaBridge.ConvergentGerms

/-! # ANNS IV.1.44. The factorial series is outside the analytic image (288). -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Kazama
namespace LinearTube
namespace PowerGerm
variable {A D T : Opens ℂ} {m i j : ℕ} (hm : 0 < m)

/-- A direct Cauchy bound for every point of this model of ℂ{u}. -/
theorem exponential_bound (x : O hm) :
    ∃ M R : ℝ,0 < R ∧ ∀ n,‖formal hm x n‖ ≤ M * R ^ n := by
  obtain ⟨i,f,rfl⟩ := (discs hm).represents x
  let r := isRadial hm i
  let g := Kazama.extend (values (ball hm i) f)
  have a : AnalyticOnNhd ℂ g (ball hm i) := analytic f
  obtain ⟨R,q⟩ := r.exists_radius
  obtain ⟨M,e⟩ := (isCompact_sphere (0:ℂ) R).exists_bound_of_continuousOn
    (a.continuousOn.mono (r.circle q))
  refine ⟨M,R⁻¹,inv_pos.mpr q.1,fun n => ?_⟩
  change ‖formal hm (ofDisc hm i f) n‖ ≤ _
  rw [formal_apply]
  simpa only [zpow_neg,zpow_natCast,inv_pow] using r.bound a q (n:ℤ) e

def factorial : ℕ → ℂ := fun n => n.factorial

theorem factorial_not_mem : factorial ∉ range (formal hm) := by
  rintro ⟨f,hf⟩
  obtain ⟨M,R,hR,h⟩ := exponential_bound hm f
  rw [hf] at h
  have t := (FloorSemiring.tendsto_pow_div_factorial_atTop R).const_mul M
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds (show M * 0 < 1 by simp))).exists
  have e : M * R ^ n < (n.factorial:ℝ) := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hn
    exact hn
  exact e.not_ge (by simpa [factorial] using h n)

theorem not_surjective : ¬ Surjective (formal hm) :=
  fun h => factorial_not_mem hm (h _)

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
