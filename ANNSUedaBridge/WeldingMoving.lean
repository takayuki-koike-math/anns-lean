module

public import ANNSUedaBridge.WeldingMinimum

/-! # ANNS III.3.11. Balls moving in a fixed outward direction. -/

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

variable {c q s : ℝ → ℂ} {t : ℝ}

theorem depart_limit (y b : ℂ) : Tendsto (depart y b) (𝓝[>] 0) (𝓝 y) := by
  have e : Continuous (depart y b) := by unfold depart; fun_prop
  simpa [depart] using (e.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto

theorem depart_near {P : ℂ → Prop} (p : ∀ᶠ z in 𝓝 y, P z) (b : ℂ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall (depart y b t) (t*(b.re/2)), P z := by
  obtain ⟨δ,hδ,m⟩ := Metric.mem_nhds_iff.mp p
  have a : Tendsto (fun t : ℝ => t*(b.re/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const (b.re/2)
  have t := a.add ((depart_limit y b).dist tendsto_const_nhds (b := y))
  rw [dist_self,zero_add] at t
  filter_upwards [t.eventually (gt_mem_nhds hδ)] with u hu z hz
  apply m
  rw [mem_ball]
  exact lt_of_le_of_lt ((dist_triangle _ (depart y b u) _).trans
    (add_le_add_left (mem_closedBall.mp hz) _)) hu

theorem moving (hy : y ∈ rim) (hb : 0 < b.re)
    (p : ∀ᶠ t in 𝓝[>] (0:ℝ), c t ∈ closedBall (depart y b t) (t*(b.re/2))) :
    Tendsto c (𝓝[>] 0) (𝓝[outside \ {y}] y) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · intro s hs
    change ∀ᶠ t in 𝓝[>] (0:ℝ), c t ∈ s
    filter_upwards [depart_near (P:=fun x => x ∈ s) hs b,p] with t w h
    exact w _ h
  filter_upwards [self_mem_nhdsWithin,p] with t ht u
  have h := depart_mem hy hb ht u
  exact ⟨h.le,fun e => h.ne ((show ‖y‖ = 1 from hy).symm.trans
    (congrArg norm (show c t = y from e).symm))⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
