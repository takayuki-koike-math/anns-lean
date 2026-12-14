module

public import ANNS.ChapterI.ManifoldFlows
public import Mathlib.Topology.Maps.Proper.Basic

/-! # A common flow time on a compact band, for ANNS I.8.7 -/

@[expose] public section
open Set Metric

namespace ANNS.ManifoldLocalFlows

variable {M : Type*} [TopologicalSpace M]

theorem uniform_time_on_compact {K : Set M} (hK : IsCompact K)
    {U : Set (ℝ × M)} (hU : IsOpen U) (h0 : ∀ x ∈ K,(0,x) ∈ U) :
    ∃ ε > 0,Ioo (-ε) ε ×ˢ K ⊆ U := by
  obtain ⟨a,b,ha,_,h0a,hKb,hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK hU
    (show ({0} : Set ℝ) ×ˢ K ⊆ U from by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      have ht0 : t=0 := mem_singleton_iff.mp ht
      rw [ht0]
      exact h0 x hx)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (ha.mem_nhds (h0a (mem_singleton 0)))
  refine ⟨ε,hε,fun z hz ↦ hab ⟨hball ?_,hKb hz.2⟩⟩
  simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hz.1

theorem uniform_time_band {f : M → ℝ} {R : ℝ} (hR : 0<R)
    (hK : IsCompact (f ⁻¹' Icc (-R) R)) {U : Set (ℝ × M)}
    (hU : IsOpen U) (h0 : ∀ x,(0,x) ∈ U) :
    ∃ ε > 0,ε≤R ∧ Ioo (-ε) ε ×ˢ (f ⁻¹' Ioo (-ε) ε) ⊆ U := by
  obtain ⟨δ,hδ,hbox⟩ := uniform_time_on_compact hK hU (fun x _ ↦ h0 x)
  refine ⟨min δ R,lt_min hδ hR,min_le_right _ _,?_⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  apply hbox
  exact ⟨⟨by linarith [ht.1,min_le_left δ R],by linarith [ht.2,min_le_left δ R]⟩,
    ⟨by linarith [hx.1,min_le_right δ R],by linarith [hx.2,min_le_right δ R]⟩⟩

theorem uniform_time_proper {f : M → ℝ} (hf : IsProperMap f)
    {U : Set (ℝ × M)} (hU : IsOpen U) (h0 : ∀ x,(0,x) ∈ U) :
    ∃ ε > 0,Ioo (-ε) ε ×ˢ (f ⁻¹' Ioo (-ε) ε) ⊆ U := by
  obtain ⟨ε,hε,_,hbox⟩ := uniform_time_band (show (0 : ℝ)<1 by norm_num)
    (hf.isCompact_preimage isCompact_Icc) hU h0
  exact ⟨ε,hε,hbox⟩

end ANNS.ManifoldLocalFlows
