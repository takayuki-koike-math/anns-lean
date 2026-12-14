module

public import ANNS.ChapterI.GermTaylor

/-! # ANNS I.9.2(ii) — the order factorization and discrete valuation ring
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

open PowerSeries
variable {c : ℂ} {f : ℂ → ℂ}

def value (c : ℂ) : O c →+* ℂ := (constantCoeff (R := ℂ)).comp (taylor c)

theorem value_germ (hf : AnalyticAt ℂ f c) : value c (germ hf) = f c := by
  let P := taylor c (germ hf)
  have h : Expands c f P := expand hf
  have hs : HasSum (term P (c-c)) (f c) := by
    unfold Expands at h
    exact h.self_of_nhds
  have ht : HasSum (term P (c-c)) (term P (c-c) 0) :=
    hasSum_single 0 (fun n hn ↦ by simp [term,hn])
  exact (show value c (germ hf) = term P (c-c) 0 by
    simp [term,coeff_zero_eq_constantCoeff,P,value]).trans (ht.unique hs)

theorem unit_of_nonzero (hf : AnalyticAt ℂ f c) (h : f c ≠ 0) : IsUnit (germ hf) := by
  apply IsUnit.of_mul_eq_one (germ (hf.inv h))
  rw [← germ_mul,← germ_one,germ_eq]
  filter_upwards [hf.continuousAt.eventually_ne h] with z hz using mul_inv_cancel₀ hz

theorem unit_iff (a : O c) : IsUnit a ↔ value c a ≠ 0 := by
  constructor
  · intro h
    exact (h.map (value c)).ne_zero
  · obtain ⟨f,hf,rfl⟩ := represent a
    rw [value_germ]
    exact unit_of_nonzero hf

theorem unit_iff_taylor (a : O c) : IsUnit a ↔ IsUnit (taylor c a) :=
  ⟨fun h ↦ h.map _,fun h ↦ (unit_iff a).mpr (h.map (constantCoeff (R := ℂ))).ne_zero⟩

theorem w_irreducible (c : ℂ) : Irreducible (w c) := by
  refine ⟨w_not_unit c,?_⟩
  intro a b h
  have hh := congrArg (taylor c) h
  rw [map_mul,taylor_w] at hh
  rw [unit_iff_taylor,unit_iff_taylor]
  exact PowerSeries.irreducible_X.isUnit_or_isUnit hh

theorem factorization {a : O c} (h : a ≠ 0) :
    ∃ n : ℕ, ∃ u : (O c)ˣ, a = w c ^ n * (u : O c) := by
  obtain ⟨f,hf,rfl⟩ := represent a
  obtain ⟨n,g,hg,hne,he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    ((germ_eq_zero hf).not.mp h)
  refine ⟨n,(unit_of_nonzero hg hne).unit,?_⟩
  change germ hf = germ (f := fun z ↦ z-c) (analyticAt_id.sub analyticAt_const) ^ n * germ hg
  rw [← germ_pow,← germ_mul,germ_eq]
  exact he

instance dvr (c : ℂ) : IsDiscreteValuationRing (O c) := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨w c,w_irreducible c,?_⟩
  intro a ha
  obtain ⟨n,u,hu⟩ := factorization ha
  exact ⟨n,u,hu.symm⟩

theorem ideals (I : Ideal (O c)) (h : I ≠ ⊥) : ∃ n : ℕ, I = Ideal.span {w c ^ n} :=
  IsDiscreteValuationRing.ideal_eq_span_pow_irreducible h (w_irreducible c)

end ANNS.HolomorphicGerm
