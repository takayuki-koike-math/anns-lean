module

public import ANNS.ChapterIII.ImplicitGraph

/-! # ANNS III.1.14. First and second jets of the implicit solution -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Jet

open Set Filter Asymptotics Metric
open scoped Topology ContDiff Classical

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {x : E}

variable {P : E × ℝ → ℝ} {K : E → ℝ}

theorem Graph.jet (h : Graph P K) (hp : ContDiffAt ℝ 2 P 0) (hk : ContDiffAt ℝ 2 K 0)
    (hd : ∀ v, fderiv ℝ P 0 v = -v.2) :
    fderiv ℝ K 0 = 0 ∧ ∀ u v, sndD K 0 u v = sndD P 0 (u,0) (v,0) := by
  let G : E → E × ℝ := fun u ↦ (u,K u)
  have hg : ContDiffAt ℝ 2 G 0 := contDiffAt_id.prodMk hk
  have h0 : G 0 = 0 := Prod.ext rfl h.zero
  have hg' := (hasFDerivAt_id (𝕜 := ℝ) (0:E)).prodMk
    (hk.differentiableAt (by norm_num)).hasFDerivAt
  have dG (u : E) : fderiv ℝ G 0 u = (u, fderiv ℝ K 0 u) := by
    rw [show fderiv ℝ G 0 = _ from hg'.fderiv];rfl
  have e : P ∘ G =ᶠ[𝓝 (0:E)] fun _ ↦ 0 := h.equation
  have hP : ContDiffAt ℝ 2 P (G 0) := by rwa [h0]
  have e₁ : fderiv ℝ K 0 = 0 := by
    have hh := e.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hP.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
      h0,fderiv_fun_const] at hh
    apply ContinuousLinearMap.ext
    intro u
    have hh' := DFunLike.congr_fun hh u
    rw [ContinuousLinearMap.comp_apply,hd,dG] at hh'
    exact neg_eq_zero.mp hh'
  refine ⟨e₁, fun u v ↦ ?_⟩
  have hh := sndD_const (f := P ∘ G) (w := 0) h.equation u v
  have h₂ : (sndD G 0 u v).2 = sndD K 0 u v :=
    (sndD_linear_comp (ContinuousLinearMap.snd ℝ E ℝ) hg u v).symm
  rw [sndD_comp hP hg,h0,hd,h₂,dG,dG,e₁] at hh
  exact (neg_add_eq_zero.mp hh)

theorem sndD_zero_of_diag (hf : ContDiffAt ℝ 2 f x) (hd : ∀ u, sndD f x u u = 0) :
    fderiv ℝ (fderiv ℝ f) x = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have h := hd (u+v)
  unfold sndD at h hd
  rw [map_add (fderiv ℝ (fderiv ℝ f) x),add_apply,map_add,map_add,hd,hd,zero_add,add_zero,
    hf.isSymmSndFDerivAt (by simp) v u] at h
  rw [← two_smul ℝ,smul_eq_zero,or_iff_right (two_ne_zero (α := ℝ))] at h
  exact h

end ANNS.ChapterIII.Jet
