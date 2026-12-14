module

public import ANNS.ChapterI.SubharmonicLog
public import ANNS.ChapterI.GermOrder

/-! # I.9.5 — isolating the logarithmic singularity and its valuation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace
open scoped ENat
variable {U : Set ℂ} {c : ℂ}

variable {f : ℂ → ℂ} {p : ℂ}

def multiplicity (f : ℂ → ℂ) (c : ℂ) : ℕ := (analyticOrderAt f c).toNat

theorem finite_order (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    (hp : p ∈ U) (hn : f p ≠ 0) (hc : c ∈ U) : analyticOrderAt f c ≠ ⊤ := by
  intro h
  have he : f =ᶠ[𝓝 c] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp h
  exact hn (hf.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ ↦ analyticAt_const) hU hc he hp)

theorem multiplicity_order (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    (hp : p ∈ U) (hn : f p ≠ 0) (hc : c ∈ U) :
    (multiplicity f c : ℕ∞) =
      IsDiscreteValuationRing.addVal (HolomorphicGerm.O c)
        (HolomorphicGerm.germ (hf c hc)) := by
  rw [HolomorphicGerm.order_germ]
  exact ENat.natCast_toNat (finite_order hf hU hp hn hc)

theorem log_local_form (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    (hp : p ∈ U) (hn : f p ≠ 0) (hc : c ∈ U) :
    ∃ g : ℂ → ℂ,AnalyticAt ℂ g c ∧ g c ≠ 0 ∧
      HarmonicAt (fun z ↦ Real.log (‖g z‖ ^ 2)) c ∧
      (∀ᶠ z in 𝓝 c, f z = (z-c)^multiplicity f c * g z) ∧
      ∀ᶠ z in 𝓝[≠] c, logSq f z =
        ↑((multiplicity f c : ℝ) * Real.log (‖z-c‖ ^ 2) + Real.log (‖g z‖ ^ 2)) := by
  obtain ⟨g,hg,hne,he⟩ := (hf c hc).analyticOrderAt_eq_natCast.mp
    (ENat.natCast_toNat (finite_order hf hU hp hn hc)).symm
  refine ⟨g,hg,hne,logSq_harmonic hg hne,he,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds] with z hz hz' hg'
  have hu : z-c ≠ 0 := sub_ne_zero.mpr hz
  change f z = (z-c)^multiplicity f c * g z at hz'
  have hfz : f z ≠ 0 := hz'.symm ▸ mul_ne_zero (pow_ne_zero _ hu) hg'
  rw [logSq,ite_eq_right hfz,hz',norm_mul,norm_pow,mul_pow,← pow_mul,
    mul_comm (multiplicity f c),pow_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_pow]

end ANNS.OneVariable
