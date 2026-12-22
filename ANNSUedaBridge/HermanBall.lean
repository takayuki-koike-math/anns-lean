module

public import ANNSUedaBridge.HardyGain
public import ANNS.ChapterI.Topology

/-! # ANNS III.3.13. Uniform invariant closed balls from the strict derivative at zero scale. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

variable {δ : ℂ} {r : ℝ} {U : Set H} {T : H → H}

structure HalfOn (T : H → H) (U : Set H) : Prop where
  maps : MapsTo T U U
  lip : LipschitzOnWith (1/2) T U

theorem shrinking {F : ℂ × H → H} {P : ℂ × H → Prop}
    (d : HasStrictFDerivAt F (0 : (ℂ × H) →L[ℂ] H) (0,b))
    (v : F (0,b) = b) (q : ∀ᶠ u in 𝓝 ((0:ℂ),b), P u) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℂ, ‖δ‖ ≤ r →
      HalfOn (fun a => F (δ,a)) (closedBall b r) ∧ ∀ a ∈ closedBall b r, P (δ,a) := by
  obtain ⟨s,hs,h⟩ := d.exists_lipschitzOnWith_of_nnNorm_lt (1/2) (by simp)
  obtain ⟨r,hr,t⟩ := Metric.mem_nhds_iff.mp (inter_mem hs q)
  refine ⟨r/2,by positivity,fun δ hδ => ?_⟩
  have e : ∀ x ∈ closedBall b (r/2), (δ,x) ∈ s ∧ P (δ,x) := by
    intro x hx
    apply t
    rw [mem_ball,Prod.dist_eq,dist_zero_right]
    exact (max_le hδ (mem_closedBall.mp hx)).trans_lt (by linarith)
  refine ⟨⟨?_,LipschitzOnWith.of_dist_le_mul ?_⟩,fun x hx => (e x hx).2⟩
  · intro x hx
    have m := h.dist_le_mul _ (e x hx).1 _ (mem_of_mem_nhds hs)
    rw [v,Prod.dist_eq,dist_zero_right] at m
    refine mem_closedBall.mpr (m.trans ?_)
    exact mul_le_of_le_one_left (by positivity : 0 ≤ max ‖δ‖ (dist x b))
      (by norm_num : ((1/2:NNReal):ℝ) ≤ 1) |>.trans (max_le hδ (mem_closedBall.mp hx))
  intro x hx y hy
  simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist x y)] using
    h.dist_le_mul _ (e x hx).1 _ (e y hy).1

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
