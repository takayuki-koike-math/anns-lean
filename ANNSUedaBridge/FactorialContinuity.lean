module

public import ANNSUedaBridge.FactorialFunctional

/-! # ANNS IV.3.4. The factorial functional is continuous in the final germ topology -/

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

theorem factorial_on_disc (i : ℕ) :
    Continuous ((factorialFunctional hm).comp (ofDisc hm i)) := by
  let A := ball hm i
  let r := isRadial hm i
  obtain ⟨R,q⟩ := r.exists_radius
  let d : C(↥(Loop R),↥A) := ⟨Set.inclusion (r.circle q),continuous_inclusion _⟩
  let g := fun f : Space A => (values A f).comp d
  let L : ℝ := ∑' n,(R⁻¹)^n / (n.factorial:ℝ)
  have cg : Continuous g :=
    (ContinuousMap.continuous_precomp d).comp (values A).continuous
  have hz : g 0 = 0 := by
    change (values A 0).comp d = 0
    rw [map_zero]
    rfl
  have bound (f : Space A) :
      ‖factorialFunctional hm (ofDisc hm i f)‖ ≤ ‖g f‖ * L := by
    refine factorialFunctional_bound hm _ (M:=‖g f‖) (R:=R⁻¹) (fun n => ?_)
    rw [formal_apply]
    have e (w : ℂ) (hw : w ∈ Loop R) :
        ‖Kazama.extend (values A f) w‖ ≤ ‖g f‖ := by
      rw [extend_eq _ (r.circle q hw)]
      exact (g f).norm_coe_le_norm ⟨w,hw⟩
    simpa only [zpow_neg,zpow_natCast,inv_pow] using r.bound (analytic f) q (n:ℤ) e
  apply continuous_of_continuousAt_zero
  unfold ContinuousAt
  rw [map_zero]
  have t : Tendsto (fun f => ‖g f‖ * L) (𝓝 (0 : Space A)) (𝓝 0) := by
    have hc : Continuous (fun f => ‖g f‖ * L) := cg.norm.mul continuous_const
    have h := hc.tendsto 0
    rw [hz,norm_zero,zero_mul] at h
    exact h
  exact squeeze_zero_norm bound t

theorem factorial_continuous : Continuous (factorialFunctional hm) :=
  ((discs hm).final _).mpr (factorial_on_disc hm)

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
