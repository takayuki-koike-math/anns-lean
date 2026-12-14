module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ANNS.ChapterI.ContinuationGerms
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # I.8.65. The common real principal part and the local differential inequality. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.UniqueContinuation

open Filter Topology Metric
open scoped ContDiff
variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Module

/-- The principal part acts on every component with the same real coefficients.
Real-linear lower terms allow coupling, also after realification. -/
structure System (ι E F : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  basis : Basis ι ℝ E
  a : E → ι → ι → ℝ
  B : E → (E →L[ℝ] F) →L[ℝ] F
  C : E → F →L[ℝ] F

def RegularPrincipal (a : E → ι → ι → ℝ) (U : Set E) : Prop :=
  (∀ i j,ContDiffOn ℝ ∞ (fun x ↦ a x i j) U) ∧
  (∀ x ∈ U,∀ i j,a x i j=a x j i) ∧
  ∀ x ∈ U,∀ v : ι → ℝ,v ≠ 0 → 0 < ∑ i,∑ j,a x i j*v i*v j

def principal (b : Basis ι ℝ E) (a : E → ι → ι → ℝ) (f : E → F) (x : E) :=
  ∑ i,∑ j,a x i j • fderiv ℝ (fderiv ℝ f) x (b i) (b j)

namespace System
variable (P : System ι E F)
def Regular (U : Set E) :=
  RegularPrincipal P.a U ∧ ContinuousOn P.B U ∧ ContinuousOn P.C U

def apply (f : E → F) (x : E) :=
  principal P.basis P.a f x+P.B x (fderiv ℝ f x)+P.C x (f x)

theorem inequality {f : E → F} {x : E} (hx : P.apply f x=0)
    {K : ℝ} (hb : ‖P.B x‖ ≤ K) (hc : ‖P.C x‖ ≤ K) :
    ‖principal P.basis P.a f x‖ ≤ K*(‖f x‖+‖fderiv ℝ f x‖) := by
  unfold apply at hx
  rw [add_assoc] at hx
  rw [eq_neg_of_add_eq_zero_left hx,norm_neg,add_comm ‖f x‖,mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    (((P.B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
    (((P.C x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))))

theorem estimate_near {U : Set E} (ho : IsOpen U) (h : P.Regular U) {f : E → F}
    (hf : ∀ x ∈ U,P.apply f x=0) {x : E} (hx : x ∈ U) :
    ∃ K : ℝ,0 < K ∧ ∀ᶠ y in 𝓝 x,
      ‖principal P.basis P.a f y‖ ≤ K*(‖f y‖+‖fderiv ℝ f y‖) := by
  let K := ‖P.B x‖+‖P.C x‖+1
  have hb : ‖P.B x‖ < K := by unfold K; linarith [norm_nonneg (P.C x)]
  have hc : ‖P.C x‖ < K := by unfold K; linarith [norm_nonneg (P.B x)]
  have hu := ho.mem_nhds hx
  refine ⟨K,(norm_nonneg (P.B x)).trans_lt hb,?_⟩
  have hb' : ContinuousAt P.B x := h.2.1.continuousAt hu
  have hc' : ContinuousAt P.C x := h.2.2.continuousAt hu
  have h1 := ContinuousAt.norm (f:=P.B) hb'
  have h2 := ContinuousAt.norm (f:=P.C) hc'
  have hb'' := h1.preimage_mem_nhds (gt_mem_nhds hb)
  have hc'' := h2.preimage_mem_nhds (gt_mem_nhds hc)
  filter_upwards [hu,hb'',hc''] with y hy hyb hyc
  exact P.inequality (hf y hy) (le_of_lt hyb) (le_of_lt hyc)
end System

end ANNS.UniqueContinuation
