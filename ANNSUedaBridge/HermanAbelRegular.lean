module

public import ANNSUedaBridge.HermanAbelPowers

/-! # ANNS III.3.11. Positivity and regularity through every seam. -/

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

theorem Fundamental.smooth (a : Fundamental V b) (u : SmoothPair V) (x : ℝ) :
    AnalyticAt ℝ (prolong V b) x := by
  have k : x-(⌊x⌋:ℝ) ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one x).le⟩
  let f := fun y : ℝ => b (y-⌊x⌋)
  have j : AnalyticAt ℝ f x :=
    (a.hol _ k).comp (f:=fun y : ℝ => y-⌊x⌋) (analyticAt_id.sub analyticAt_const)
  exact ((u.int ⌊x⌋ _ (mem_univ _)).comp j).congr (a.local_eq x).symm

theorem Fundamental.positive (a : Fundamental V b) (u : SmoothPair V) (x : ℝ) :
    0 < deriv (prolong V b) x := by
  have k : x-(⌊x⌋:ℝ) ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one x).le⟩
  let f := fun y : ℝ => b (y-⌊x⌋)
  have j : AnalyticAt ℝ f x :=
    (a.hol _ k).comp (f:=fun y : ℝ => y-⌊x⌋) (analyticAt_id.sub analyticAt_const)
  rw [(a.local_eq x).deriv_eq]
  change 0 < deriv ((↑(V^⌊x⌋):CircleDeg1Lift) ∘ f) x
  rw [deriv_comp x (u.int _ _ (mem_univ _)).differentiableAt j.differentiableAt]
  apply mul_pos ((u.power ⌊x⌋).pos _)
  unfold f
  rw [deriv_comp_sub_const]
  exact a.regular _ k

theorem Fundamental.increases (a : Fundamental V b) (u : SmoothPair V) :
    StrictMono (prolong V b) := strictMono_of_deriv_pos (a.positive u)

end Herman
end
end ANNS.ChapterIII.Dynamics
