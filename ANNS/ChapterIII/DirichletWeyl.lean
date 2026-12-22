module

public import ANNS.ChapterIII.DirichletTestChart
public import ANNS.ChapterIII.DirichletWeak

/-! # ANNS III.2.176. A weakly holomorphic plane field has an analytic representative. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

open ComplexTangent TopologicalSpace Bidegree LocalDolbeault Plurisubharmonic.Representation
open OneOne Wirtinger Hypersurface
variable {n : ℕ} {Ω : Opens (H n)} {h₁ h₂ : H n → ℂ}

theorem weyl (ho : IsOpen U) (hf : Integrable f) (hw : Weak U f) :
    ∃ g : ℂ → ℂ,AnalyticOnNhd ℂ g U ∧ f =ᵐ[volume.restrict U] g := by
  have h : Integrable (f ∘ plane) :=
    (plane_measure.integrable_comp_emb plane.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hf
  have ht (i : Fin 1) (φ : Test (lineOpen U ho)) :
      (∫ x, f (plane x) * fderiv ℝ φ x (e i)) +
      I * (∫ x, f (plane x) * fderiv ℝ φ x (I • e i)) = 0 := by
    obtain ⟨ha,hb,hc⟩ := plane_test ho φ
    rw [← plane_eq i,← map_smul,smul_eq_mul,mul_one,plane_integral,plane_integral]
    exact hw.complex hf ha hb hc
  obtain ⟨k,hk,he⟩ := weyl_h (h.integrableOn.locallyIntegrableOn (s:=lineOpen U ho)) ht
  have hU : plane.symm ⁻¹' (lineOpen U ho : Set (H 1)) = U := by
    ext z
    change plane (plane.symm z) ∈ U ↔ _
    rw [plane.apply_symm_apply]
  refine ⟨k ∘ plane.symm,fun z hz => (hk _ (show plane.symm z ∈ lineOpen U ho from
    show z ∈ plane.symm ⁻¹' (lineOpen U ho : Set (H 1)) from hU.symm ▸ hz)).comp
      (plane.symm.analyticAt z),?_⟩
  have hm := inv_measure.restrict_preimage (lineOpen U ho).isOpen.measurableSet
  rw [hU] at hm
  rw [← hm.map_eq] at he
  filter_upwards [ae_of_ae_map hm.measurable.aemeasurable he] with z hz
  simpa only [plane.apply_symm_apply,comp_apply] using hz

end Planar

end ANNS.ChapterIII.Uniformization
