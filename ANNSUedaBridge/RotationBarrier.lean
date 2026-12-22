module

public import ANNSUedaBridge.RotationInvariant
public import ANNS.ChapterIII.RealSubmean

/-! # ANNS V.3.6. A strictly subharmonic periodic perturbation. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.OneVariable InnerProductSpace MeasureTheory Metric Real
open Plurisubharmonic
namespace Horizontal
variable {U : Set ℂ} {g : ℂ → ℝ} {x z : ℂ} {a b c m ε : ℝ}

theorem no_local (hc : ContinuousOn g U) (hs : SubharmonicOn (Plane.ofReal g) U)
    (hx : U ∈ 𝓝 x) (m : ℝ) (he : 0 < ε) :
    ¬ IsLocalMax (fun z => g z - m*z.im + 2*ε*z.im^2) x := by
  intro ht
  let k := fun y : ℂ => (m : ℂ)*Complex.I*y - (ε:ℂ)*y^2
  let f := fun y : ℂ => (k y).re
  let p := fun y : ℂ => ε * ‖y‖^2
  have h (y : ℂ) : g y + f y + p y = g y - m*y.im + 2*ε*y.im^2 := by
    unfold p
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [f,k,Complex.sub_re,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,sq]
    ring
  have hm : ∀ᶠ y in 𝓝 x, (g + f + p) y ≤ (g + f + p) x := by
    filter_upwards [show ∀ᶠ y in 𝓝 x, g y - m*y.im + 2*ε*y.im^2 ≤
      g x - m*x.im + 2*ε*x.im^2 from ht] with y hy
    simpa only [Pi.add_apply,h] using hy
  obtain ⟨r,hr,hw⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hx hm)
  have hd : closedBall x r ⊆ U := fun _ hy => (hw hy).1
  have hf : HarmonicOnNhd f (closedBall x |r|) :=
    fun y _ => (show AnalyticAt ℂ k y by unfold k; fun_prop).harmonicAt_re
  have hf' : CircleIntegrable f x r :=
    (hf.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have hg := (hc.mono (sphere_subset_closedBall.trans hd)).circleIntegrable hr.le
  have hp : CircleIntegrable p x r := (show Continuous p by unfold p; fun_prop).continuousOn.circleIntegrable'
  have hi := circleAverage_mono ((hg.add hf').add hp)
    (circleIntegrable_const ((g+f+p) x) x r)
    (fun y hy => (hw (sphere_subset_closedBall (show y ∈ sphere x r by
      rwa [abs_of_pos hr] at hy))).2)
  have hpe : circleAverage p x r = ε * (‖x‖^2 + r^2) := by
    change circleAverage (ε • fun y : ℂ => ‖y‖^2) x r = _
    rw [circleAverage_smul,circle_norm]; rfl
  rw [circleAverage_add (hg.add hf') hp,circleAverage_add hg hf',hf.circleAverage_eq,
    circleAverage_const,hpe,Pi.add_apply,Pi.add_apply] at hi
  unfold p at hi
  linarith [Plane.mean hc hs hr hd,mul_pos he (sq_pos_of_pos hr)]

end Horizontal

end
end ANNS.ChapterIV.Suspension
