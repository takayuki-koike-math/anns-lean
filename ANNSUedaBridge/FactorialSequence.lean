module

public import ANNSUedaBridge.FactorialFunctional

/-! # ANNS IV.3.4. The sequence N! u^N converges coefficientwise -/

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

def spike (n : ℕ) := (n.factorial:ℂ) • power hm n

theorem spike_read (n j : ℕ) :
    formal hm (spike hm n) j = if j = n then (n.factorial:ℂ) else 0 := by
  rw [spike,map_smul,Pi.smul_apply,power_coeff]
  split <;> simp

theorem spike_value (n : ℕ) : factorialFunctional hm (spike hm n) = 1 := by
  change (∑' k,formal hm (spike hm n) k / (k.factorial : ℂ)) = 1
  rw [tsum_eq_single n,spike_read,ite_eq_left rfl,div_self (by exact_mod_cast Nat.factorial_ne_zero n)]
  intro k hk
  rw [spike_read,ite_eq_right hk,zero_div]

theorem spike_formal :
    Tendsto (fun n => formal hm (spike hm n)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro k
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  simp only [Pi.zero_apply,spike_read,ite_eq_right (ne_of_lt hn)]

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
