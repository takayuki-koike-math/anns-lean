module

public import ANNSUedaBridge.WeldingLowerSide

/-! # ANNS III.3.11. Both implications of the exterior side condition. -/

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

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

theorem Straightens.identify (p : Straightens f F L x d) (q : JordanDisk f) :
    ∀ᶠ y in 𝓝 x, y ∉ filled f ↔ 0 < (L y).im := by
  filter_upwards [p.right,p.tendsto.eventually (p.above q),
    p.tendsto.eventually (p.below q),p.tendsto.eventually p.line_iff] with y i h b e
  rw [i] at h b e
  refine ⟨fun m => ?_,h⟩
  exact lt_of_le_of_ne (le_of_not_gt fun v => m (image_mono ball_inside (b v)))
    (fun v => m (image_mono rim_in (e.mpr v.symm)))

theorem Straightens.upper_limit (p : Straightens f F L x d) (q : JordanDisk f) :
    Tendsto L (𝓝[(filled f)ᶜ] x) (𝓝[upperSide] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨p.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (p.identify q)] with y hy v
  exact v.mp hy

theorem Straightens.ball_near (p : Straightens f F L x d) (c : ℝ) (h : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 0, closedBall (F z) (c*z.im) ⊆ U := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  have t : Tendsto (fun z : ℂ => c*z.im + dist (F z) x) (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=c)).mul (Complex.continuous_im.tendsto 0)).add
      (p.forward.dist (tendsto_const_nhds (x:=x)))
  filter_upwards [t.eventually (gt_mem_nhds hr)] with z hz y hy
  exact hb (mem_ball.mpr ((dist_triangle y (F z) x).trans_lt
    ((add_le_add (mem_closedBall.mp hy) le_rfl).trans_lt hz)))

end Welding
end
end ANNS.ChapterIII.Dynamics
