module

public import ANNS.ChapterI.GermClassification

/-! # Appendix p.854 — the valuation agrees with analytic vanishing order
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

namespace ANNS.HolomorphicGerm

variable {c : ℂ} {f : ℂ → ℂ}

open IsDiscreteValuationRing

theorem order_germ (hf : AnalyticAt ℂ f c) :
    addVal (O c) (germ hf) = analyticOrderAt f c := by
  by_cases he : ∀ᶠ z in 𝓝 c, f z = 0
  · rw [(germ_eq_zero hf).mpr he,analyticOrderAt_eq_top.mpr he,AddValuation.map_zero]
  obtain ⟨n,g,hg,hne,heq⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr he
  rw [hf.analyticOrderAt_eq_natCast.mpr ⟨g,hg,hne,heq⟩]
  apply addVal_def _ (unit_of_nonzero hg hne).unit (w_irreducible c)
  rw [mul_comm]
  change germ hf = germ (f := fun z ↦ z-c) (analyticAt_id.sub analyticAt_const) ^ n * germ hg
  rw [← germ_pow,← germ_mul,germ_eq]
  exact heq

theorem order_taylor (a : O c) : (taylor c a).order = addVal (O c) a := by
  by_cases h : a = 0
  · rw [h,map_zero,PowerSeries.order_zero,AddValuation.map_zero]
  obtain ⟨n,u,hu⟩ := factorization h
  rw [addVal_def a u (w_irreducible c) n (hu.trans (mul_comm _ _)),hu,map_mul,map_pow,
    taylor_w,PowerSeries.order_mul,PowerSeries.order_X_pow]
  have hv := (u.isUnit.map (taylor c)).map (PowerSeries.constantCoeff (R := ℂ))
  rw [not_ne_iff.mp (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.not.mpr hv.ne_zero),add_zero]

end ANNS.HolomorphicGerm
