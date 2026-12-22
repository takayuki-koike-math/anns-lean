module

public import ANNSUedaBridge.RotationRectangle

/-! # ANNS V.3.6. The periodic maximum principle on a closed substrip. -/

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
variable {S : Data}

structure Good (S : Data) (g : ℂ → ℝ) : Prop where
  cont : ContinuousOn g S.strip
  sub : SubharmonicOn (Plane.ofReal g) S.strip
  per : Periodic S g

namespace Good
variable (h : Good S g)
include h

theorem perturbed (ha : Height S a) (hc : Height S c) (hx : x.im ∈ Icc a c)
    {M : ℝ} (hl : peak g a - m*a ≤ M) (hr : peak g c - m*c ≤ M) (he : 0 < ε) :
    g x - m*x.im ≤ M + 2*ε*(a^2+c^2) := by
  let f := fun z : ℂ => g z - m*z.im + 2*ε*z.im^2
  have hp : Periodic S f := by
    intro z hz n
    simp [f,h.per z hz n]
  have hu : ContinuousOn g (rect a c) := h.cont.mono fun _ hz => band ha hc hz.2
  obtain ⟨z,hz,hmax⟩ := (rect_compact a c).exists_isMaxOn (rect_nonempty (hx.1.trans hx.2))
    (show ContinuousOn f (rect a c) by unfold f; fun_prop)
  have hupp (y : ℂ) (hy : y.im ∈ Icc a c) : f y ≤ f z := by
    obtain ⟨w,hw,heq⟩ := reduce hp ha hc hy
    exact heq.symm.le.trans (hmax hw)
  have edge : z.im = a ∨ z.im = c := by
    by_contra! ht
    have hn : ∀ᶠ y in 𝓝 z, y.im ∈ Ioo a c :=
      Complex.continuous_im.continuousAt.eventually (Ioo_mem_nhds
        (hz.2.1.lt_of_ne ht.1.symm) (hz.2.2.lt_of_ne ht.2))
    apply no_local h.cont h.sub (S.open_strip.mem_nhds (band ha hc hz.2)) m he
    exact hn.mono fun y hy => hupp y (Ioo_subset_Icc_self hy)
  have hle := hupp x hx
  unfold f at hle
  have h₀ : 0 ≤ ε*x.im^2 := by positivity
  rcases edge with hza | hzc
  · have h₁ := le_peak h.cont h.per ha hza
    rw [hza] at hle
    linarith [show 0 ≤ ε*c^2 by positivity]
  · have h₁ := le_peak h.cont h.per hc hzc
    rw [hzc] at hle
    linarith [show 0 ≤ ε*a^2 by positivity]

theorem max (ha : Height S a) (hc : Height S c) (hx : x.im ∈ Icc a c)
    {M : ℝ} (hl : peak g a - m*a ≤ M) (hr : peak g c - m*c ≤ M) :
    g x - m*x.im ≤ M := by
  have ht : Tendsto (fun e : ℝ => M + 2*e*(a^2+c^2)) (𝓝[>] 0)
      (𝓝 (M + 2*0*(a^2+c^2))) :=
    (show Continuous (fun e : ℝ => M + 2*e*(a^2+c^2)) by fun_prop).continuousAt.continuousWithinAt
  simpa using ge_of_tendsto ht (eventually_mem_nhdsWithin.mono
    fun _ he => h.perturbed ha hc hx hl hr he)

end Good
end Horizontal

end
end ANNS.ChapterIV.Suspension
