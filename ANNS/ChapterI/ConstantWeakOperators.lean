module

public import ANNS.ChapterI.EuclideanMollifiers

/-! # Actual weak constant-coefficient operators in arbitrary finite dimension

A finite complex linear combination of ordered derivatives acts on actual
tempered distributions. Its maximal L2 graph is closed, single valued and
densely defined. Translations and normalized smoothing preserve this graph.
This will be applied to Wirtinger derivatives, including data for which the
separate real weak derivatives have not yet been shown to belong to L2.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ContDiff SchwartzMap

namespace ANNS.ConstantWeak
open WeakJets

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (c : ι → ℂ) (w : ι → List E)

def distributionOperator : 𝓢'(E,ℂ) →L[ℂ] 𝓢'(E,ℂ) := ∑ i,c i • distributionWord (w i)

def schwartzOperator : 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ) := ∑ i,c i • schwartzWord (w i)

theorem distributionOperator_translate (T U : 𝓢'(E,ℂ)) (t : E)
    (h : ∀ φ : 𝓢(E,ℂ),U φ=T (SchwartzMap.compSubConstCLM ℂ (-t) φ)) :
    ∀ φ : 𝓢(E,ℂ),distributionOperator c w U φ=
      distributionOperator c w T (SchwartzMap.compSubConstCLM ℂ (-t) φ) := by
  intro φ
  simp only [distributionOperator,sum_apply,smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [distributionWord_translate (w i) T U t h]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem distributionOperator_schwartz (f : 𝓢(E,ℂ)) :
    distributionOperator c w (SchwartzMap.toTemperedDistributionCLM E ℂ μ f)=
      SchwartzMap.toTemperedDistributionCLM E ℂ μ (schwartzOperator c w f) := by
  simp only [distributionOperator,schwartzOperator,sum_apply,smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [distributionWord_schwartz]

def graphMap : (Lp ℂ 2 μ × Lp ℂ 2 μ) →L[ℂ] 𝓢'(E,ℂ) :=
  ((distributionOperator c w).comp (Lp.toTemperedDistributionCLM ℂ μ 2)).comp
    (ContinuousLinearMap.fst ℂ _ _)-
    (Lp.toTemperedDistributionCLM ℂ μ 2).comp (ContinuousLinearMap.snd ℂ _ _)

abbrev graph : Submodule ℂ (Lp ℂ 2 μ × Lp ℂ 2 μ) := (graphMap c w μ).ker

theorem mem_graph (u v : Lp ℂ 2 μ) : (u,v) ∈ graph c w μ ↔
    distributionOperator c w (Lp.toTemperedDistributionCLM ℂ μ 2 u)=
      Lp.toTemperedDistributionCLM ℂ μ 2 v := by
  simp [graph,graphMap,sub_eq_zero]

def realization : Operator.Map (Lp ℂ 2 μ) (Lp ℂ 2 μ) := (graph c w μ).toLinearPMap

theorem realization_graph : (realization c w μ).graph=graph c w μ := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨f,g⟩ h hf
  apply lp_distribution_injective μ
  have H := (mem_graph c w μ f g).mp h
  simpa only [show f=0 from hf,map_zero] using H.symm

theorem realization_closed : (realization c w μ).IsClosed := by
  change IsClosed ((realization c w μ).graph : Set (Lp ℂ 2 μ × Lp ℂ 2 μ))
  rw [realization_graph]
  exact (graphMap c w μ).isClosed_ker

theorem schwartz_graph (f : 𝓢(E,ℂ)) :
    (f.toLp 2 μ,(schwartzOperator c w f).toLp 2 μ) ∈ graph c w μ := by
  rw [mem_graph]
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_toLp_eq]
  exact distributionOperator_schwartz c w μ f

theorem realization_dense : Dense ((realization c w μ).domain : Set (Lp ℂ 2 μ)) :=
  (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := μ) (p := 2) (by norm_num)).mono (by
    rintro _ ⟨f,rfl⟩
    apply LinearPMap.mem_domain_of_mem_graph
    rw [realization_graph]
    exact schwartz_graph c w μ f)

theorem graph_shift (t : E) {u v : Lp ℂ 2 μ} (h : (u,v) ∈ graph c w μ) :
    (L2Translations.shift μ t u,L2Translations.shift μ t v) ∈ graph c w μ := by
  rw [mem_graph] at h ⊢
  ext φ
  rw [distributionOperator_translate c w _ _ t (lp_distribution_shift μ t u),lp_distribution_shift,h]

theorem graph_mean (ν : Measure E) [IsProbabilityMeasure ν] {u v : Lp ℂ 2 μ}
    (h : (u,v) ∈ graph c w μ) :
    (L2Translations.mean μ ν u,L2Translations.mean μ ν v) ∈ graph c w μ :=
  L2Translations.mean_mem_closed_relation μ (graph c w μ) (graphMap c w μ).isClosed_ker
    (fun t _ _ ht ↦ graph_shift c w μ t ht) ν h

theorem graph_mollify (θ : E → ℝ) (hc : Continuous θ) (hs : HasCompactSupport θ)
    (hn : ∀ y,0 ≤ θ y) (hm : ∫ y,θ y ∂μ=1) {u v : Lp ℂ 2 μ}
    (h : (u,v) ∈ graph c w μ) :
    (EuclideanMollifiers.mollify μ θ u,EuclideanMollifiers.mollify μ θ v) ∈ graph c w μ := by
  let : IsProbabilityMeasure (ProbabilityKernels.measure μ θ) :=
    ProbabilityKernels.probability μ θ (hc.integrable_of_hasCompactSupport hs) hn hm
  rw [EuclideanMollifiers.mollify_eq_mean μ θ hc hn,EuclideanMollifiers.mollify_eq_mean μ θ hc hn]
  exact graph_mean c w μ (ProbabilityKernels.measure μ θ) h

end ANNS.ConstantWeak
