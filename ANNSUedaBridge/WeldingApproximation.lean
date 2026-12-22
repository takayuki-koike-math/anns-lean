module

public import ANNSUedaBridge.WeldingPerturbation

/-! # ANNS III.3.11. The first proof of Corollary 1 in [ABC]. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {θ : ℝ}

theorem every_turn (hx : x ∈ rim) : ∃ t, turn t = x := by
  exact ⟨chartTurn x 0, (turn_chart hx 0).trans (plot_zero _)⟩

theorem turn_bound (hr : 0 < r) (p : ∀ z ∈ closedBall (0:ℂ) r, ‖h z‖ < 1/10)
    (q : ∀ t, ‖f (scale r (turn t)) - h (scale r (turn t))‖ ≤ 1/10) :
    ∀ z ∈ rim, ‖(f ∘ scale r) z‖ ≤ 1/5 := by
  intro z hz
  obtain ⟨t,rfl⟩ := every_turn hz
  have u := p _ (show scale r (turn t) ∈ closedBall 0 r from
    mem_closedBall_zero_iff.mpr (scale_rim hr hz).le)
  rw [comp_apply]
  linarith [q t,norm_le_norm_sub_add (f (scale r (turn t))) (h (scale r (turn t)))]

/-- In normalized coordinates the radius is exactly one, the image lies
in the disk of radius one fifth, and the parametrization is injective
on the closed disk with nowhere stationary smooth boundary. -/
structure SmoothDisc (θ : ℝ) (f : ℂ → ℂ) : Prop where
  irrational : Irrational θ
  zero : f 0 = 0
  disc : DiffContOnCl ℂ f (ball 0 1)
  maximal : Maximal f
  small : MapsTo f inside (closedBall 0 (1/5))
  action : RotationChart f (Quadratic.family θ) (rot θ) (ball 0 (1/2))
  inj : InjOn f inside
  loop : Loop f

theorem smooth_disc (p : Perturbation) : ∃ θ f, SmoothDisc θ f := by
  obtain ⟨α,h,r,v,m,w,hr,d,j⟩ := seed
  obtain ⟨θ,f,q,x,t,u,a,c,s,e⟩ := p α h v m w r hr d (1/10) (by norm_num)
  have k := a.analyticOnNhd
  rw [u,eball_ofReal] at k
  have z : DiffContOnCl ℂ f (ball 0 r) := by
    refine ⟨k.differentiableOn,?_⟩
    rwa [closure_ball _ hr.ne']
  have y := scale_diff hr z
  have b := turn_bound hr j e
  have g := quadratic_chart y b (scale_equation r t)
  have i := (irrational_iff θ).mpr x
  have l := Complex.ofReal_ne_zero.mpr hr.ne'
  have non := (scale_first r t).trans_ne l
  refine ⟨θ,f ∘ scale r,x,?_,y,?_,?_,g,g.injOn i y non,g.embedding i y non s⟩
  · simp [scale,t.zero]
  · apply rescale_radius a.hasFPowerSeriesAt l
    rwa [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact fun _ hz => mem_closedBall_zero_iff.mpr (boundary_bound y b hz)

end Welding
end
end ANNS.ChapterIII.Dynamics
