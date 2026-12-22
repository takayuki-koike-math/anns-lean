module

public import ANNS.ChapterIII.CupChartStokes

/-! # ANNS III.2, (202)–(203). Integrability, linearity and invariance of the simplex integral -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

variable {σ τ : ModelSpace p → H n}

def density (σ : ModelSpace p → H n) (η : Local Ω) (x : ModelSpace p) : ℂ :=
  Frame.chartForm p η (σ x) (vectors σ x)

theorem density_integrable (h : Near σ Ω) (η : Local Ω) :
    IntegrableOn (density σ η) (simplex p) := by
  obtain ⟨U,o,e,r,t⟩ := h
  have hp := FormPullback.pullback_smooth σ (Frame.chartForm p η) o r
    (Frame.chart_smooth η) t
  have hi : Continuous (fun w : ModelSpace p [⋀^Fin p]→L[ℝ] ℂ => w (fun i => Pi.single i 1)) :=
    by fun_prop
  exact ((hi.comp_continuousOn hp.continuousOn).mono e).integrableOn_compact
    (simplex_isCompact p)

theorem localIntegral_add (h : Near σ Ω) (η ξ : Local Ω) :
    localIntegral σ (η+ξ) = localIntegral σ η + localIntegral σ ξ := by
  refine Eq.trans ?_ (integral_add (density_integrable h η) (density_integrable h ξ))
  apply setIntegral_congr_fun (simplex_isCompact p).measurableSet
  intro x _
  simp only [Frame.chartForm_add,Pi.add_apply,ContinuousAlternatingMap.add_apply]

theorem localIntegral_sub (h : Near σ Ω) (η ξ : Local Ω) :
    localIntegral σ (η-ξ) = localIntegral σ η - localIntegral σ ξ := by
  refine Eq.trans ?_ (integral_sub (density_integrable h η) (density_integrable h ξ))
  apply setIntegral_congr_fun (simplex_isCompact p).measurableSet
  intro x _
  simp only [Frame.chartForm,map_sub,ContinuousAlternatingMap.sub_apply]

theorem localIntegral_eq {D : Opens (H n)} {η : Local Ω} {ξ : Local D}
    (e : ∀ x ∈ simplex p,evaluate Ω (σ x) η = evaluate D (σ x) ξ) :
    localIntegral σ η = localIntegral σ ξ := by
  apply setIntegral_congr_fun (simplex_isCompact p).measurableSet
  intro x hx
  simp only [Frame.chartForm,e x hx]

theorem localIntegral_eqOn (e : EqOn σ τ (simplex p)) (η : Local Ω) :
    localIntegral σ η = localIntegral τ η := by
  apply integral_congr_ae
  filter_upwards [simplex_ae_mem_interior p] with x hx
  have h : σ =ᶠ[𝓝 x] τ :=
    Filter.Eventually.mono (isOpen_interior.mem_nhds hx) (fun y hy => e (interior_subset hy))
  have hv : vectors σ x = vectors τ x := by
    funext i
    rw [vectors,vectors,h.fderiv_eq]
  rw [h.eq_of_nhds,hv]

theorem localIntegral_mul {D : Opens (H n)} {η : Local Ω} {ξ : Local D}
    (c : ℂ) (e : ∀ x ∈ simplex p,evaluate Ω (σ x) η = c • evaluate D (σ x) ξ) :
    localIntegral σ η = c * localIntegral σ ξ := by
  unfold localIntegral
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (simplex_isCompact p).measurableSet
  intro x hx
  simp only [Frame.chartForm,e x hx,map_smul,ContinuousAlternatingMap.smul_apply,smul_eq_mul]

end ANNS.ChapterIII.IntersectionCup
