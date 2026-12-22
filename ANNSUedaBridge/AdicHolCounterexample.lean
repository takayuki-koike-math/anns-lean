module

public import ANNSUedaBridge.AdicHolPole

/-! # ANNS IV.2.20–24. The series of IV.2.20 is not in the colimit of the section rings -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

def poles : PowerSeries (O 0) :=
  PowerSeries.mk (fun k => if k = 0 then 0 else inverseGerm k)

theorem coeff_zero : PowerSeries.coeff 0 poles = 0 := by simp [poles]

theorem coeff_positive (k : ℕ) (h : 0 < k) :
    PowerSeries.coeff k poles = inverseGerm k := by simp [poles,h.ne']

theorem enters (h : (0 : ℂ) ∈ U) : ∃ k : ℕ, 0 < k ∧ (k : ℂ)⁻¹ ∈ U := by
  obtain ⟨r,v,t⟩ := Metric.isOpen_iff.mp U.isOpen _ h
  obtain ⟨k,hk⟩ := exists_nat_gt r⁻¹
  have a : 0 < (k : ℝ) := (inv_pos.mpr v).trans hk
  refine ⟨k,by exact_mod_cast a,t ?_⟩
  rw [Metric.mem_ball,dist_zero_right,norm_inv,Complex.norm_natCast]
  exact (inv_lt_comm₀ a v).mpr hk

theorem omitted : poles ∉ (compare 0).range := by
  intro e
  obtain ⟨U,h,t⟩ := (common_iff _).mp e
  obtain ⟨V,hv,i,q⟩ := disc h
  obtain ⟨k,p,b⟩ := enters hv
  obtain ⟨a,s⟩ := t k
  exact no_disc k hv q b p
    ⟨restrict i a,((germ_restrict i hv a).trans s).trans (coeff_positive k p)⟩

theorem remark_2_20 : Injective (compare 0) ∧ ¬ Surjective (compare 0) :=
  ⟨compare_injective _,fun h => omitted (h poles)⟩

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
