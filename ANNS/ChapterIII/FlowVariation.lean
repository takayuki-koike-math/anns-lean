module

public import ANNS.ChapterIII.FlowMixed
public import ANNS.ChapterIII.TangentJacobian

/-! # ANNS III.1, p.368. The variational equation for a real flow of a holomorphic field -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 585000

namespace ANNS.ChapterIII.Flow

open Complex
open scoped ComplexConjugate Classical

open Function Set Filter LocalFlows ComplexTangent OneOne Jacobian
open scoped Topology ContDiff Matrix

variable {n : ℕ} {v : H n → H n} {U W : Set (H n)} {ε t : ℝ} {x : H n}
  {φ : ℝ → H n → H n}

variable (hf : IsLocalFlow v U W ε φ)
    (hs : ContDiffOn ℝ ∞ (uncurry φ) (Ioo (-ε) ε ×ˢ W))

include hf in
theorem slice_diff (ht : t ∈ Ioo (-ε) ε) (hx : x ∈ W) :
    DifferentiableAt ℝ (φ t) x := by
  have h := hf.differentiable.differentiableAt
    ((isOpen_Ioo.prod hf.open_domain).mem_nhds (show (t,x) ∈ _ from ⟨ht,hx⟩))
  have d := h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  exact d.differentiableAt

include hf hs in
theorem variation (hv : DifferentiableOn ℂ v U) (ht : t ∈ Ioo (-ε) ε) (hx : x ∈ W)
    (w : H n) :
    HasDerivAt (fun s ↦ fderiv ℝ (φ s) x w)
      (fderiv ℂ v (φ t x) (fderiv ℝ (φ t) x w)) t := by
  have ho := (show IsOpen (Ioo (-ε) ε) from isOpen_Ioo).prod hf.open_domain
  have hn := ho.mem_nhds (show (t,x) ∈ _ from ⟨ht,hx⟩)
  have h := mixed_deriv ((hs.contDiffAt hn).of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp))
    ((eventually_mem_set.mpr hn).mono fun _ h ↦
      hf.differentiable.differentiableAt (ho.mem_nhds h)) w
  have he : (fun y ↦ deriv (fun s ↦ φ s y) t) =ᶠ[𝓝 x] v ∘ φ t :=
    (hf.open_domain.eventually_mem hx).mono fun y hy ↦ (hf.hasDeriv y hy t ht).deriv
  have hd := hv.differentiableAt (hf.open_target.mem_nhds (hf.mapsTo t ht x hx))
  rw [he.fderiv_eq,(hd.hasFDerivAt.restrictScalars ℝ |>.comp x
    (slice_diff hf ht hx).hasFDerivAt).fderiv] at h
  exact h

def B (φ : ℝ → H n → H n) (x w : H n) (s : ℝ) :=
  (1/2:ℂ) • (fderiv ℝ (φ s) x w + I • fderiv ℝ (φ s) x (I • w))

include hf hs in
theorem variation_B (hv : DifferentiableOn ℂ v U) (ht : t ∈ Ioo (-ε) ε) (hx : x ∈ W)
    (w : H n) : HasDerivAt (B φ x w) (fderiv ℂ v (φ t x) (B φ x w t)) t := by
  have h := ((variation hf hs hv ht hx w).add
    ((variation hf hs hv ht hx (I • w)).const_smul I)).const_smul (1/2:ℂ)
  simp only [B,map_smul,map_add]
  exact h

include hf in
theorem initial_B (hx : x ∈ W) (w : H n) : B φ x w 0 = 0 := by
  have he : φ 0 =ᶠ[𝓝 x] id := (hf.open_domain.eventually_mem hx).mono (fun y hy ↦ hf.initial y hy)
  simp only [B,he.fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply,smul_smul,I_mul_I,
    neg_one_smul,add_neg_cancel,smul_zero]

end ANNS.ChapterIII.Flow
