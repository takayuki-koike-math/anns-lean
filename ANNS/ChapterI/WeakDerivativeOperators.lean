module

public import ANNS.ChapterI.CompactJetDistributions
public import ANNS.ChapterI.UnboundedOperators

/-! # Closed, densely defined weak derivatives on actual L²

The graph is the equation that the distribution of the output equals the
ordered distributional derivative of the input. Injectivity of the L²
embedding proves that this relation is single valued. Closedness follows
from continuity of those distribution maps; Schwartz density supplies a
dense domain. No elliptic estimate or regularity premise is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology
open scoped ContDiff SchwartzMap

namespace ANNS.WeakJets
open SmoothFields SmoothPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def weakGraphMap (w : List E) :
    (Lp ℂ 2 μ × Lp ℂ 2 μ) →L[ℂ] 𝓢'(E,ℂ) :=
  ((distributionWord w).comp (Lp.toTemperedDistributionCLM ℂ μ 2)).comp
    (ContinuousLinearMap.fst ℂ _ _)-
    (Lp.toTemperedDistributionCLM ℂ μ 2).comp (ContinuousLinearMap.snd ℂ _ _)

abbrev weakGraph (w : List E) : Submodule ℂ (Lp ℂ 2 μ × Lp ℂ 2 μ) :=
  (weakGraphMap μ w).ker

theorem mem_weakGraph (w : List E) (f g : Lp ℂ 2 μ) :
    (f,g) ∈ weakGraph μ w ↔
      distributionWord w (Lp.toTemperedDistributionCLM ℂ μ 2 f)=Lp.toTemperedDistributionCLM ℂ μ 2 g := by
  simp [weakGraph,weakGraphMap,sub_eq_zero]

def weakDerivative (w : List E) : Operator.Map (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  (weakGraph μ w).toLinearPMap

theorem weakDerivative_graph (w : List E) : (weakDerivative μ w).graph=weakGraph μ w := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨f,g⟩ h hf
  apply lp_distribution_injective μ
  have H := (mem_weakGraph μ w f g).mp h
  simpa only [show f=0 from hf,map_zero] using H.symm

theorem weakDerivative_closed (w : List E) : (weakDerivative μ w).IsClosed := by
  change IsClosed ((weakDerivative μ w).graph : Set (Lp ℂ 2 μ × Lp ℂ 2 μ))
  rw [weakDerivative_graph]
  exact (weakGraphMap μ w).isClosed_ker

/-- The maximal L² domain, expressed without an unspecified derivative symbol. -/
theorem weakDerivative_domain (w : List E) (f : Lp ℂ 2 μ) :
    f ∈ (weakDerivative μ w).domain ↔ ∃ g : Lp ℂ 2 μ,
      distributionWord w (Lp.toTemperedDistributionCLM ℂ μ 2 f)=Lp.toTemperedDistributionCLM ℂ μ 2 g := by
  rw [LinearPMap.mem_domain_iff,weakDerivative_graph]
  exact exists_congr (fun g ↦ mem_weakGraph μ w f g)

theorem weakDerivative_schwartz_graph (w : List E) (f : 𝓢(E,ℂ)) :
    (f.toLp 2 μ,(schwartzWord w f).toLp 2 μ) ∈ (weakDerivative μ w).graph := by
  rw [weakDerivative_graph,mem_weakGraph]
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_toLp_eq]
  exact distributionWord_schwartz μ w f

theorem weakDerivative_schwartz_domain (w : List E) (f : 𝓢(E,ℂ)) :
    f.toLp 2 μ ∈ (weakDerivative μ w).domain :=
  LinearPMap.mem_domain_of_mem_graph (weakDerivative_schwartz_graph μ w f)

theorem weakDerivative_dense (w : List E) : Dense ((weakDerivative μ w).domain : Set (Lp ℂ 2 μ)) :=
  (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := μ) (p := 2) (by norm_num)).mono (by
    rintro _ ⟨f,rfl⟩
    exact weakDerivative_schwartz_domain μ w f)

theorem weakDerivative_compact_graph {n m : ℕ} (b : Fin n → E) (α : MultiIndex n m)
    (f : compactSubmodule E) :
    (partialL2 b μ (zeroIndex n) f,partialL2 b μ α f) ∈
      (weakDerivative μ ((canonicalWord α).map b)).graph := by
  rw [weakDerivative_graph,mem_weakGraph]
  exact (partialL2_distribution μ b α f).symm

end ANNS.WeakJets
