module

public import ANNSUedaBridge.SchwarzianChain

/-! # ANNS III.3.13. Uniqueness of the scalar linear equation in analytic germs. -/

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

namespace Schwarzian
variable {f g h u v : ℂ → ℂ} {x z μ : ℂ} {n : ℕ}

/-- Uniqueness for the scalar equation u' = v u with u(0)=0,
using the leading term of the analytic germ. -/
theorem zero_of_linear (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (hz : u 0 = 0) (he : ∀ᶠ z in 𝓝 (0:ℂ), deriv u z = v z * u z) :
    u =ᶠ[𝓝 0] (fun _ => 0) := by
  by_contra h
  obtain ⟨n,b,hb,h0,t⟩ := hu.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
  simp only [sub_zero,smul_eq_mul] at t
  rcases n with _|n
  · exact h0 (by simpa [hz] using t.self_of_nhds.symm)
  have c : Jet.Contact u (fun _ => 0) (n+1) b := by
    refine ⟨hb,?_⟩
    filter_upwards [t] with z e
    rw [sub_zero,e]
  have d := Jet.differentiate hu analyticAt_const c
  have e : (fun z => ((n:ℂ)+1) * b z + z * deriv b z) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun z => v z * (z * b z)) := by
    filter_upwards [self_mem_nhdsWithin,d.2.filter_mono nhdsWithin_le_nhds,
      t.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds] with z hn hd ht hy
    apply mul_left_cancel₀ (pow_ne_zero n (show z ≠ 0 from hn))
    rw [← hd,deriv_const',sub_zero,hy,ht,pow_succ]
    ring
  have s : ContinuousAt (fun z => ((n:ℂ)+1) * b z + z * deriv b z) 0 :=
    (continuousAt_const.mul hb.continuousAt).add (continuousAt_id.mul hb.deriv.continuousAt)
  have r : ContinuousAt (fun z => v z * (z * b z)) 0 :=
    hv.continuousAt.mul (continuousAt_id.mul hb.continuousAt)
  have eqn := tendsto_nhds_unique ((s.tendsto.mono_left nhdsWithin_le_nhds).congr' e)
    (r.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [zero_mul,add_zero,mul_zero] at eqn
  exact (mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n)) h0) eqn

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
