module

public import ANNSUedaBridge.HermanAbelInterval

/-! # ANNS III.3.11. A single analytic representative across every integer seam. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}

theorem Fundamental.germ_zero (a : Fundamental V b) : prolong V b =ᶠ[𝓝 0] b := by
  filter_upwards [a.seam,Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with y e h
  rcases le_or_gt 0 y with l|l
  · exact prolong_start V b ⟨l,h.2⟩
  apply (toOrderIso V).injective
  rw [coe_toOrderIso,← prolong_next,← e]
  exact prolong_start V b ⟨by linarith [h.1],by linarith⟩

theorem Fundamental.germ (a : Fundamental V b) (h : x ∈ Ico (0:ℝ) 1) :
    prolong V b =ᶠ[𝓝 x] b := by
  rcases h.1.eq_or_lt with rfl|u
  · exact a.germ_zero
  filter_upwards [Ioo_mem_nhds u h.2] with y hy
  exact prolong_start V b ⟨hy.1.le,hy.2⟩

theorem Fundamental.local_eq (a : Fundamental V b) (x : ℝ) :
    prolong V b =ᶠ[𝓝 x] fun y =>
      (↑(V^⌊x⌋):CircleDeg1Lift) (b (y-⌊x⌋)) := by
  have c : Tendsto (fun y : ℝ => y-⌊x⌋) (𝓝 x) (𝓝 (Int.fract x)) :=
    tendsto_id.sub_const _
  filter_upwards [c.eventually (a.germ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)] with y e
  have j := prolong_integer V b (y-⌊x⌋) ⌊x⌋
  rw [sub_add_cancel,e] at j
  exact j

end Herman
end
end ANNS.ChapterIII.Dynamics
