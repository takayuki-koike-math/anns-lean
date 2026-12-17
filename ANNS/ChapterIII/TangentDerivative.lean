module

public import ANNS.ChapterIII.DefiningFunction

/-! # ANNS III.1.16(iv). Differentiation along a regular level set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 495000

namespace ANNS.ChapterIII.Defining

open Set Filter Function
open scoped Topology ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {ρ σ : E → ℝ} {x : E} {k : ℕ∞}

variable [CompleteSpace E] {M : Set E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : E → F} {u : E}

/-- A derivative in a tangent direction depends only on the trace of the function
on the level set. Differentiability just at the base point is sufficient. -/
theorem tangent_deriv_zero (hr : Defines M 2 ρ x) (hf : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, y ∈ M → f y = 0) (hu : fderiv ℝ ρ x u = 0) :
    fderiv ℝ f x u = 0 := by
  obtain ⟨Φ,hx,hp,hl,hΦ,hi⟩ := coordinates hr.regularity hr.zero hr.regular (by norm_num)
  let K := (fderiv ℝ ρ x).ker
  let P : ℝ × K →L[ℝ] ℝ × K :=
    (0 : ℝ × K →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ K)
  have dΦ := (show ContDiffAt ℝ 2 Φ x from Filter.Eventually.self_of_nhds hΦ)
    |>.differentiableAt (by norm_num)
  have di : DifferentiableAt ℝ Φ.symm (Φ x) := by
    rw [hp]
    exact (show ContDiffAt ℝ 2 Φ.symm 0 from Filter.Eventually.self_of_nhds hi)
      |>.differentiableAt (by norm_num)
  let G := f ∘ Φ.symm
  have dg : DifferentiableAt ℝ G (Φ x) :=
    (show DifferentiableAt ℝ f (Φ.symm (Φ x)) by rwa [Φ.left_inv hx]).comp _ di
  have e : f =ᶠ[𝓝 x] G ∘ Φ := by
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply,G,Φ.left_inv hy]
  have e' : G ∘ P =ᶠ[𝓝 (Φ x)] fun _ ↦ 0 := by
    have hp' : P (Φ x) = Φ x := by rw [hp,map_zero]
    have ht : Tendsto P (𝓝 (Φ x)) (𝓝 (Φ x)) := by
      simpa only [hp'] using P.continuous.tendsto (Φ x)
    have hs : Tendsto Φ.symm (𝓝 (Φ x)) (𝓝 x) := by
      simpa only [Φ.left_inv hx] using di.continuousAt.tendsto
    filter_upwards [ht.eventually (Φ.open_target.mem_nhds (Φ.map_source hx)),
      ht.eventually (hs.eventually h),ht.eventually (hs.eventually hr.zeroSet)] with y hy hz he
    apply hz
    apply he.mpr
    rw [← hl,Φ.right_inv hy]
    rfl
  have hP : P (fderiv ℝ Φ x u) = fderiv ℝ Φ x u := by
    let L := ContinuousLinearMap.fst ℝ ℝ K
    have he : ρ = L ∘ Φ := (funext hl).symm
    have hh := (L.hasFDerivAt.comp x dΦ.hasFDerivAt).fderiv
    rw [← he] at hh
    rw [hh] at hu
    exact Prod.ext hu.symm rfl
  have h' := e'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [show P (Φ x) = Φ x by rw [hp,map_zero]];exact dg)
      P.differentiableAt,show P (Φ x) = Φ x by rw [hp,map_zero],
    P.fderiv,fderiv_fun_const] at h'
  rw [e.fderiv_eq,fderiv_comp x dg dΦ,ContinuousLinearMap.comp_apply,← hP]
  exact DFunLike.congr_fun h' _

theorem tangent_deriv_eq (hr : Defines M 2 ρ x) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (he : ∀ᶠ y in 𝓝 x, y ∈ M → f y = g y)
    (hu : fderiv ℝ ρ x u = 0) : fderiv ℝ f x u = fderiv ℝ g x u := by
  have h := tangent_deriv_zero hr (hf.sub hg)
    (he.mono fun _ h hy ↦ sub_eq_zero.mpr (h hy)) hu
  rw [fderiv_sub hf hg,sub_apply,sub_eq_zero] at h
  exact h

end ANNS.ChapterIII.Defining
