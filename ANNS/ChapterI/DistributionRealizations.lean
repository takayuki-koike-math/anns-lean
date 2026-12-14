module

public import ANNS.ChapterI.UnboundedOperators
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-! # Maximal vector-valued L2 realizations of distribution operators

The graph is an equality of actual tempered distributions. Injectivity of
the L2 embedding proves that it defines a single-valued partial linear map;
continuity in the distribution topology proves closedness. A Schwartz
intertwiner supplies a dense domain without a regularity assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology
open scoped SchwartzMap

namespace ANNS.DistributionRealization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem embedding_injective : Injective (Lp.toTemperedDistributionCLM F μ 2) :=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

def graphMap (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) :
    (Lp F 2 μ × Lp F 2 μ) →L[ℂ] 𝓢'(E,F) :=
  (P.comp (Lp.toTemperedDistributionCLM F μ 2)).comp (ContinuousLinearMap.fst ℂ _ _)-
    (Lp.toTemperedDistributionCLM F μ 2).comp (ContinuousLinearMap.snd ℂ _ _)

abbrev graph (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) := (graphMap μ P).ker

theorem mem_graph (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) (u v : Lp F 2 μ) :
    (u,v) ∈ graph μ P ↔ P (Lp.toTemperedDistributionCLM F μ 2 u)=Lp.toTemperedDistributionCLM F μ 2 v := by
  simp [graph,graphMap,sub_eq_zero]

def realization (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) : Operator.Map (Lp F 2 μ) (Lp F 2 μ) :=
  (graph μ P).toLinearPMap

theorem realization_graph (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) :
    (realization μ P).graph=graph μ P := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨u,v⟩ h hu
  apply embedding_injective μ
  have hv := (mem_graph μ P u v).mp h
  simpa only [show u=0 from hu,map_zero] using hv.symm

theorem realization_closed (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) : (realization μ P).IsClosed := by
  change IsClosed ((realization μ P).graph : Set (Lp F 2 μ × Lp F 2 μ))
  rw [realization_graph]
  exact (graphMap μ P).isClosed_ker

theorem realization_domain (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) (u : Lp F 2 μ) :
    u ∈ (realization μ P).domain ↔ ∃ v : Lp F 2 μ,
      P (Lp.toTemperedDistributionCLM F μ 2 u)=Lp.toTemperedDistributionCLM F μ 2 v := by
  rw [LinearPMap.mem_domain_iff,realization_graph]
  exact exists_congr (fun v ↦ mem_graph μ P u v)

theorem schwartz_graph (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) (Q : 𝓢(E,F) → 𝓢(E,F))
    (hPQ : ∀ f : 𝓢(E,F),P (SchwartzMap.toTemperedDistributionCLM E F μ f)=
      SchwartzMap.toTemperedDistributionCLM E F μ (Q f)) (f : 𝓢(E,F)) :
    (f.toLp 2 μ,(Q f).toLp 2 μ) ∈ (realization μ P).graph := by
  rw [realization_graph,mem_graph]
  simpa only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_toLp_eq] using hPQ f

theorem realization_dense (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) (Q : 𝓢(E,F) → 𝓢(E,F))
    (hPQ : ∀ f : 𝓢(E,F),P (SchwartzMap.toTemperedDistributionCLM E F μ f)=
      SchwartzMap.toTemperedDistributionCLM E F μ (Q f)) :
    Dense ((realization μ P).domain : Set (Lp F 2 μ)) :=
  (SchwartzMap.denseRange_toLpCLM (F := F) (μ := μ) (p := 2) (by norm_num)).mono (by
    rintro _ ⟨f,rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (schwartz_graph μ P Q hPQ f))

end ANNS.DistributionRealization
