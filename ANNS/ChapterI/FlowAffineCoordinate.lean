module

public import ANNS.ChapterI.ManifoldFlows
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! # ANNS I.8.8: the base coordinate changes affinely along the flow -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped Manifold ContDiff

namespace ANNS.ManifoldLocalFlows

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {v : (x : M) → TangentSpace 𝓘(ℝ,E) x}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem integral_scalar_derivative {γ : ℝ → M} {S : Set ℝ} (hS : IsOpen S)
    (hγ : IsMIntegralCurveOn γ v S) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hfv : ∀ x,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x (v x)=1) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (f ∘ γ) 1 t := by
  have hγd := (hγ.isMIntegralCurveAt (hS.mem_nhds ht)).hasMFDerivAt
  have hfd := (hf.mdifferentiable (by simp) (γ t)).hasMFDerivAt
  have hc := hfd.comp t hγd
  convert! hc.hasFDerivAt.hasDerivAt using 1
  change 1=mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (γ t) ((1 : ℝ) • v (γ t))
  rw [one_smul,hfv]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem IsFlow.affine_coordinate {U : Set (ℝ × M)} {φ : ℝ × M → M}
    (h : IsFlow v U φ) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hfv : ∀ x,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x (v x)=1)
    {t : ℝ} {x : M} (ht : (t,x) ∈ U) : f (φ (t,x))=f x+t := by
  let S := {t | (t,x) ∈ U}
  have hS : IsOpen S := h.open_domain.preimage (continuous_id.prodMk continuous_const)
  have hd (u : ℝ) (hu : u ∈ S) : HasDerivAt (fun u ↦ f (φ (u,x))) 1 u :=
    integral_scalar_derivative hS (h.integral x) hf hfv hu
  have ha (u : ℝ) : HasDerivAt (fun u ↦ f x+u) 1 u := (hasDerivAt_id u).const_add (f x)
  have he := hS.eqOn_of_deriv_eq (h.connected_times x).isPreconnected
    (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ (ha u).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd u hu).deriv.trans (ha u).deriv.symm)
    (h.zero_mem x) (by simp [h.initial x])
  exact he ht

end ANNS.ManifoldLocalFlows

namespace ANNS.ChapterI

theorem lemma_8_8 {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {v : (x : M) → TangentSpace 𝓘(ℝ,E) x} {U : Set (ℝ × M)} {φ : ℝ × M → M}
    (hφ : ANNS.ManifoldLocalFlows.IsFlow v U φ)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hfv : ∀ x,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x (v x)=1)
    {t : ℝ} {x : M} (ht : (t,x) ∈ U) : f (φ (t,x))=f x+t :=
  hφ.affine_coordinate hf hfv ht

end ANNS.ChapterI
