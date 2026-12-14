module

public import ANNS.ChapterI.BoundedDistributionMultipliers
public import ANNS.ChapterI.EuclideanLaplacian

/-! # Variable scalar leading coefficients in every dimension

For P u = a(x) Delta u + c(x) u, a bounded temperate inverse of a
proves H2 regularity from the maximal L2 graph. Bounded a and c also give
the converse, so the domain is exactly H2. This is an actual variable
principal coefficient theorem with Hilbert fibers, not a general elliptic
system or a global bundle-patching theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution
open scoped SchwartzMap Laplacian

namespace ANNS.VariableScalarLaplacian
open BoundedDistributionMultipliers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def distributionOperator (a c : E → ℂ) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  (smulLeftCLM F a).comp (LineDeriv.laplacianCLM ℂ E 𝓢'(E,F))+smulLeftCLM F c

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem distributionOperator_apply (a c : E → ℂ) (u : 𝓢'(E,F)) :
    distributionOperator a c u=smulLeftCLM F a (Δ u)+smulLeftCLM F c u := by
  simp only [distributionOperator,add_apply,ContinuousLinearMap.comp_apply,
    TemperedDistribution.laplacianCLM_apply]

theorem reverse_regular {a b c : E → ℂ}
    (hat : a.HasTemperateGrowth) (hbt : b.HasTemperateGrowth) (hct : c.HasTemperateGrowth)
    (hab : ∀ x,a x*b x=1) (hb : MemLp b ⊤ volume) (hc : MemLp c ⊤ volume)
    {u : 𝓢'(E,F)} (hu : MemSobolev 0 2 u)
    (hP : MemSobolev 0 2 (distributionOperator a c u)) : MemSobolev 2 2 u := by
  have haΔ : MemSobolev 0 2 (smulLeftCLM F a (Δ u)) := by
    have h := hP.sub (sobolev_zero_mul hct hc hu)
    simpa only [distributionOperator_apply,add_sub_cancel_right] using h
  have hΔ := sobolev_zero_mul hbt hb haΔ
  rw [inverse_cancel hat hbt hab] at hΔ
  exact EuclideanRegularity.laplacian_l2_reverse hu hΔ

def maximal (a c : E → ℂ) :
    Operator.Map (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) :=
  DistributionRealization.realization volume (distributionOperator a c)

theorem maximal_graph (a c : E → ℂ) (u v : Lp F 2 (volume : Measure E)) :
    (u,v) ∈ (maximal (F := F) a c).graph ↔
      smulLeftCLM F a (Δ (Lp.toTemperedDistributionCLM F volume 2 u))+
        smulLeftCLM F c (Lp.toTemperedDistributionCLM F volume 2 u)=
          Lp.toTemperedDistributionCLM F volume 2 v := by
  rw [maximal,DistributionRealization.realization_graph,DistributionRealization.mem_graph,
    distributionOperator_apply]

theorem maximal_closed (a c : E → ℂ) : (maximal (F := F) a c).IsClosed :=
  DistributionRealization.realization_closed volume _

theorem maximal_domain {a b c : E → ℂ}
    (hat : a.HasTemperateGrowth) (hbt : b.HasTemperateGrowth) (hct : c.HasTemperateGrowth)
    (hab : ∀ x,a x*b x=1) (ha : MemLp a ⊤ volume) (hb : MemLp b ⊤ volume)
    (hc : MemLp c ⊤ volume) (u : Lp F 2 (volume : Measure E)) :
    u ∈ (maximal (F := F) a c).domain ↔
      MemSobolev 2 2 (Lp.toTemperedDistributionCLM F volume 2 u) := by
  rw [maximal,DistributionRealization.realization_domain]
  constructor
  · intro h
    exact reverse_regular hat hbt hct hab hb hc (memSobolev_zero_iff.mpr ⟨u,rfl⟩)
      (memSobolev_zero_iff.mpr h)
  · intro h
    apply memSobolev_zero_iff.mp
    rw [distributionOperator_apply]
    exact (sobolev_zero_mul hat ha (by simpa using h.laplacian)).add
      (sobolev_zero_mul hct hc (h.mono (by norm_num)))

end ANNS.VariableScalarLaplacian
