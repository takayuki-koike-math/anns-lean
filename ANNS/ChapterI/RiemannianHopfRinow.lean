module

public import ANNS.ChapterI.RiemannianCompactBalls

/-! # Metric completeness implies properness for the Riemannian distance

Split a nearly minimizing path at the first prescribed distance using the intermediate value theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.RiemannianCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Fin n → ℝ) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsRiemannianManifold 𝓘(ℝ,Fin n → ℝ) M]
local notation "I" => 𝓘(ℝ,Fin n → ℝ)

include n in
theorem subdivision : Subdivision M := by
  intro x y a b ha hb hxy
  by_cases h : dist x y ≤ a
  · exact ⟨y,h,by simpa using hb⟩
  have hlt : riemannianEDist I x y < ENNReal.ofReal (a+b) := by
    rw [← IsRiemannianManifold.out,edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hxy
  obtain ⟨γ,hx,hy,hs,hl⟩ := exists_lt_of_riemannianEDist_lt hlt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    ((show Continuous (fun z : M ↦ dist x z) from continuous_const.dist continuous_id).comp_continuousOn hs.continuousOn) (show a ∈ Icc (dist x (γ 0)) (dist x (γ 1))
      from by rw [hx,hy,dist_self]; exact ⟨ha,(not_le.mp h).le⟩)
  change dist x (γ t) = a at he
  refine ⟨γ t,he.le,?_⟩
  have h₁ := riemannianEDist_le_pathELength
    (hs.mono (Icc_subset_Icc le_rfl ht.2)) hx rfl ht.1
  have h₂ := riemannianEDist_le_pathELength
    (hs.mono (Icc_subset_Icc ht.1 le_rfl)) rfl hy ht.2
  have h₃ := lt_of_le_of_lt (add_le_add h₁ h₂) (by rw [pathELength_add ht.1 ht.2]; exact hl :
    _ < ENNReal.ofReal (a+b))
  rw [← IsRiemannianManifold.out,← IsRiemannianManifold.out,edist_dist,edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg,ENNReal.ofReal_lt_ofReal_iff (by linarith),he] at h₃
  linarith

include n in
theorem proper [CompleteSpace M] : ProperSpace M := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  exact proper_of_subdivision (subdivision (n := n))

end ANNS.RiemannianCutoff
