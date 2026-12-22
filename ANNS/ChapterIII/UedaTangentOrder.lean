module

public import ANNS.ChapterIII.UedaPoleHessian

/-! # ANNS V.4.6. Product, conjugation and addition for tangential vanishing -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2170000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {m k : ℕ} {p y : ℂ × ℂ} {f g : ℂ × ℂ → ℂ} {χ : ℂ × ℂ → ℝ} {t ε : ℝ}

namespace Plane

theorem horizontal (hg : ContDiffAt ℝ 2 g y) :
    levi (fun z => z.2 * g z) y T T = y.2 * levi g y T T := by
  have h : levi Prod.snd y T T = 0 :=
    levi_zero_Db (Eventually.of_forall fun _ => Db_holomorphic differentiableAt_snd T) T
  have e : D Prod.snd y T = 0 := by
    rw [D_holomorphic differentiableAt_snd,fderiv_snd]
    rfl
  rw [levi_mul (f := Prod.snd) contDiffAt_snd hg,h,Db_holomorphic differentiableAt_snd,e]
  ring

namespace TangentOrder

theorem base (hf : ContDiffAt ℝ 2 f p) : TangentOrder p 0 f := by
  intro F h
  simp only [pow_zero,one_mul] at h
  exact (show levi f p T T * 0 = 0 from mul_zero _) ▸
    (levi_limit hf (near p) (tendsto_const_nhds (x := T))
      (tendsto_const_nhds (x := T))).mul h

theorem zero (k : ℕ) (h : ∀ᶠ y in 𝓝 p, levi f y T T = 0) :
    TangentOrder p k f := by
  intro F _
  apply (tendsto_const_nhds (x := (0:ℂ))).congr'
  filter_upwards [h.filter_mono (near p)] with y hy
  rw [hy,zero_mul]

theorem congr (hf : TangentOrder p k f) (e : f =ᶠ[𝓝 p] g) :
    TangentOrder p k g := by
  intro F h
  apply (hf F h).congr'
  filter_upwards [e.eventuallyEq_nhds.filter_mono (near p)] with y hy
  rw [levi_congr hy]

theorem add (hf : TangentOrder p k f) (hg : TangentOrder p k g)
    (df : ContDiffAt ℝ 2 f p) (dg : ContDiffAt ℝ 2 g p) :
    TangentOrder p k (fun y => f y + g y) := by
  intro F h
  have ht := (hf F h).add (hg F h)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [((c2_near df).and (c2_near dg)).filter_mono (near p)] with y hy
  rw [levi_add hy.1 hy.2,add_mul]

theorem conjugate (hf : TangentOrder p k f) (df : ContDiffAt ℝ 2 f p) :
    TangentOrder p k (fun y => conj (f y)) := by
  intro F h
  have ht := (Complex.continuous_conj.tendsto _).comp (hf (co F) (conj_right h))
  rw [map_zero] at ht
  apply ht.congr'
  filter_upwards [(c2_near df).filter_mono (near p)] with y hy
  simp only [Function.comp_apply,co,map_mul,starRingEnd_self_apply,levi_conj hy]

theorem step (hf : TangentOrder p k f) (df : ContDiffAt ℝ 2 f p) :
    TangentOrder p (k+1) (fun y => y.2 * f y) := by
  intro F h
  have e : Tendsto (fun y => y.2^k * (y.2 * F y)) (puncture p) (𝓝 0) := by
    simpa only [pow_succ,mul_assoc] using h
  apply (hf (fun y => y.2 * F y) e).congr'
  filter_upwards [(c2_near df).filter_mono (near p)] with y hy
  rw [horizontal hy,mul_assoc,mul_left_comm]

theorem neg (hf : TangentOrder p k f) (df : ContDiffAt ℝ 2 f p) :
    TangentOrder p k (fun y => -f y) := by
  intro F h
  have ht := (hf F h).neg
  rw [neg_zero] at ht
  apply ht.congr'
  filter_upwards [(c2_near df).filter_mono (near p)] with y hy
  have e : (fun z => -f z) = (fun z => (-1:ℂ) * f z) := by ext; simp
  rw [e,levi_scale _ hy,neg_one_mul,neg_mul]

end TangentOrder

end Plane

end ANNS.ChapterIII.UedaLevi
