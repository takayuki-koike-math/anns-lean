module

public import ANNSUedaBridge.DynamicsContraction

/-! # ANNS III.3.8. The order and holomorphic remainder at a superattracting point -/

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

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


/-- The remainder after the leading monomial is divisible by the next
power in the local analytic ring, as on p. 563. -/
def Leading (f : ℂ → ℂ) (d : ℕ) (a : ℂ) : Prop :=
  a ≠ 0 ∧ ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), f z = a * z^d + z^(d+1) * b z

theorem leading_iff (ha : a ≠ 0) :
    Leading f d a ↔ ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ b 0 = a ∧
      ∀ᶠ z in 𝓝 (0:ℂ), f z = z^d * b z := by
  constructor
  · rintro ⟨_,b,hb,u⟩
    refine ⟨fun z => a + z * b z,analyticAt_const.add (analyticAt_id.mul hb),by simp,?_⟩
    filter_upwards [u] with z hz
    rw [hz,pow_succ]
    ring
  rintro ⟨b,hb,h0,u⟩
  refine ⟨ha,dslope b 0,hb.dslope 0,?_⟩
  filter_upwards [u] with z hz
  rw [hz,pow_succ,mul_assoc,Jet.slope,h0]
  ring

theorem Leading.hasDeriv (hf : Leading f d a) (hd : 2 ≤ d) : HasDerivAt f 0 0 := by
  obtain ⟨b,hb,_,e⟩ := (leading_iff hf.1).mp hf
  have u := ((hasDerivAt_id' (0:ℂ)).pow d).mul hb.differentiableAt.hasDerivAt
  have v : d - 1 ≠ 0 := by omega
  have w : d ≠ 0 := by omega
  simp only [Pi.pow_apply,zero_pow v,zero_pow w,mul_zero,zero_mul,add_zero] at u
  exact u.congr_of_eventuallyEq e

theorem Fixed.leading (hf : Fixed f) (hs : Superattracting f) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ a, Leading f d a := by
  obtain ⟨d,b,hb,h0,e⟩ :=
    hf.analytic.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hf.nonconstant
  simp only [sub_zero,smul_eq_mul] at e
  refine ⟨d,?_,b 0,(leading_iff h0).mpr ⟨b,hb,rfl,e⟩⟩
  by_contra! hn
  have t := e.self_of_nhds
  interval_cases d
  · exact h0 (by simpa [hf.zero] using t.symm)
  · have u := (hasDerivAt_id' (0:ℂ)).mul hb.differentiableAt.hasDerivAt
    simp only [one_mul,zero_mul,add_zero] at u
    simp only [pow_one] at e
    exact h0 ((u.congr_of_eventuallyEq e).deriv.symm.trans hs)

end
end ANNS.ChapterIII.Dynamics
