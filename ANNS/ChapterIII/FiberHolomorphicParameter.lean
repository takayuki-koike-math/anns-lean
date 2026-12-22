module

public import ANNS.ChapterIII.FiberLaurentRecovery
public import Oka.Family

/-! # ANNS III.2.205. The signed circle coefficients vary holomorphically in any finite dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {U : Set E} {F : E → ℂ → ℂ}

theorem parameter (hU : IsOpen U) (p : 0 < R)
    (hc : ContinuousOn (uncurry F) (U ×ˢ Loop R))
    (hd : ∀ z ∈ Loop R, DifferentiableOn ℂ (fun x => F x z) U) (n : ℤ) :
    AnalyticOnNhd ℂ (fun x => coefficient R (F x) n) U := by
  let H (x : E) (z : Loop R) := z.val ^ (-n-1) * F x z.val
  obtain ⟨g,hg,eg⟩ := Families.lift (families E) hU H (by
    have c : Continuous (fun v : E × ↥(Loop R) => v.2.val ^ (-n-1)) :=
      (continuous_subtypeVal.comp continuous_snd).zpow₀ _ fun v => Or.inl (nz p v.2.property)
    exact c.continuousOn.mul (hc.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
      (fun v hv => ⟨hv.1,v.2.property⟩))) (fun z =>
        (differentiableOn_const _).mul (hd _ z.property))
  intro x hx
  apply (((integrate p).analyticAt _).comp (hg x hx)).congr
  filter_upwards [hU.eventually_mem hx] with y hy
  exact integrate_eq p (g y) (F y) (n := n) (fun z hz => eg y hy ⟨z,hz⟩)

theorem parameter_prod (hU : IsOpen U) (p : 0 < R)
    (hf : AnalyticOnNhd ℂ (uncurry F) (U ×ˢ Loop R)) (n : ℤ) :
    AnalyticOnNhd ℂ (fun x => coefficient R (F x) n) U := by
  apply parameter hU p hf.continuousOn _ n
  intro z hz
  exact hf.differentiableOn.comp (differentiable_id.prodMk (differentiable_const z)).differentiableOn
    (fun _ hx => ⟨hx,hz⟩)

end ANNS.ChapterIII.FiberExpansion.Laurent
