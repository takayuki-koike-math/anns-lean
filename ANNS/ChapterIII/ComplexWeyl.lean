module

public import ANNS.ChapterIII.WeakComplexLaplace

/-! # ANNS III.2.114. Smooth representatives for scalar distributions satisfying the Cauchy–Riemann system -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open ComplexGeometry.Atlas.Paired
open scoped ComplexOrder
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

open ANNS.TestFunctions Plurisubharmonic.PotentialCurrent
open ComplexGeometry.AnalyticGeometry.Integration.Restriction

theorem CR.smooth_near {T : Current Ω} (h : CR T) (hx : x ∈ Ω) :
    ∃ V : Opens (H n),x ∈ V ∧ V ≤ Ω ∧ ∃ f : H n → ℂ,ContDiff ℝ ∞ f ∧
      ∀ φ : Test Ω,tsupport φ ⊆ V → T φ = ∫ z,f z * φ z := by
  obtain ⟨W,hw,hd,u,hu,he⟩ := weyl h.laplacian (in_real hx)
  let V : Opens (H n) := ⟨(J n).symm ⁻¹' (W : Set _),W.isOpen.preimage (J n).symm.continuous⟩
  have hi : V ≤ Ω := by
    intro y hy
    have hy' : J n ((J n).symm y) ∈ Ω := hd hy
    rwa [(J n).apply_symm_apply] at hy'
  refine ⟨V,hw,hi,u ∘ (J n).symm,hu.comp (J n).symm.contDiff,fun φ hs ↦ ?_⟩
  have ht : tsupport (inReal Ω φ) ⊆ W :=
    (support_substitute (J n) φ).trans (image_subset_iff.mpr hs)
  have hf := he (inReal Ω φ) ht
  rw [real_apply,inComplex_real] at hf
  rw [hf,← (paired_lebesgue n).integral_comp (J n).toHomeomorph.measurableEmbedding]
  change _ = ∫ y,u ((J n).symm (J n y)) * φ (J n y)
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem CR.restrict_smooth {T : Current Ω} (h : CR T) (hx : x ∈ Ω) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ hi : V ≤ Ω,∃ a : Scalar V,
      restrictScalar hi T = regular volume V a.val := by
  obtain ⟨V,hv,hi,f,hf,he⟩ := h.smooth_near hx
  let a : Scalar V := ofSmooth f hf.contDiffOn
  refine ⟨V,hv,hi,a,?_⟩
  apply ContinuousLinearMap.ext
  intro ψ
  change T (TestFunction.monoCLM ℂ ψ) = _
  rw [he _ (by rw [extend_eq hi];exact ψ.tsupport_subset),extend_eq hi,
    regular_apply _ (a.property.1.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ V
  · rw [show a.val z = f z from (ofSmooth_eq _ _ hz).self_of_nhds]
  simp [ψ.zero_on_compl hz]

end ANNS.ChapterIII.LocalDolbeault
