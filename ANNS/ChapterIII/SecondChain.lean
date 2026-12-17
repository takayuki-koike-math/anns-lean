module

public import ANNS.ChapterIII.PureQuadratic

/-! # ANNS III.1.14. The second derivative chain rule on real Banach spaces -/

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

def sndD (f : E → F) (x u v : E) := fderiv ℝ (fderiv ℝ f) x u v

theorem eval_fderiv (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x u = sndD f x u v := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp [sndD]

theorem sndD_comp (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    sndD (g ∘ f) x u v =
      fderiv ℝ g (f x) (sndD f x u v) + sndD g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have hd := hf.differentiableAt (by norm_num)
  have hh : (fun y ↦ fderiv ℝ (g ∘ f) y v) =ᶠ[𝓝 x]
      fun y ↦ (fderiv ℝ g ∘ f) y (fderiv ℝ f y v) := by
    filter_upwards [hf.eventually (by simp),hd.continuousAt.eventually
        (hg.eventually (by simp))] with y hy hy'
    rw [fderiv_comp y (hy'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))]
    rfl
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdf := ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := v))).differentiableAt (by simp)
  rw [← eval_fderiv (hg.comp x hf),hh.fderiv_eq,
    fderiv_clm_apply (hdg.comp x hd) hdf,fderiv_comp x hdg hd]
  simp only [add_apply,ContinuousLinearMap.comp_apply,Function.comp_apply,eval_fderiv hf]
  rfl

theorem sndD_linear (L : E →L[ℝ] F) (x u v : E) : sndD L x u v = 0 := by
  simp [sndD,show fderiv ℝ L = fun _ ↦ L from funext (fun _ ↦ L.fderiv)]

theorem sndD_linear_comp (L : F →L[ℝ] G) (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    sndD (L ∘ f) x u v = L (sndD f x u v) := by
  rw [sndD_comp L.contDiff.contDiffAt hf,sndD_linear,L.fderiv,add_zero]

theorem sndD_const {w : F} (he : ∀ᶠ y in 𝓝 x, f y = w) (u v : E) :
    sndD f x u v = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ ↦ w := he
  simp [sndD,h.fderiv.fderiv_eq]

theorem sndD_sub {k : E → F} (hf : ContDiffAt ℝ 2 f x) (hk : ContDiffAt ℝ 2 k x) (u v : E) :
    sndD (fun y ↦ f y - k y) x u v = sndD f x u v - sndD k x u v := by
  have he : fderiv ℝ (fun y ↦ f y - k y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y - fderiv ℝ k y := by
    filter_upwards [hf.eventually (by simp),hk.eventually (by simp)] with y hy hz
    exact fderiv_fun_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  simp only [sndD,he.fderiv_eq,fderiv_fun_sub
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    ((hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)),sub_apply]

end ANNS.ChapterIII.Jet
