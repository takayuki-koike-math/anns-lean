module

public import ANNS.ChapterI.ProjectiveMaps
public import ANNS.ChapterI.CellBallModels

/-! # Coordinate flags for the projective CW decomposition -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric
open scoped LinearAlgebra.Projectivization

namespace ANNS.Projective

/-- Insert k initial coordinates and a last coordinate into complex N-space. -/
def prefixMap {N : ℕ} (k : Fin N) : ((Fin k.val → ℂ) × ℂ) →L[ℂ] (Fin N → ℂ) :=
  ContinuousLinearMap.pi (fun i ↦ if hi : i.val < k.val then
    (ContinuousLinearMap.proj ⟨i.val,hi⟩).comp (ContinuousLinearMap.fst ℂ (Fin k.val → ℂ) ℂ)
    else if i = k then ContinuousLinearMap.snd ℂ (Fin k.val → ℂ) ℂ else 0)

@[simp] theorem prefixMap_last {N : ℕ} (k : Fin N) (a : (Fin k.val → ℂ) × ℂ) :
    prefixMap k a k = a.2 := by simp [prefixMap]

theorem prefixMap_before {N : ℕ} (k : Fin N) (a : (Fin k.val → ℂ) × ℂ)
    (i : Fin N) (hi : i.val < k.val) : prefixMap k a i = a.1 ⟨i.val,hi⟩ := by
  change i < k at hi
  simp [prefixMap,hi]

theorem prefixMap_after {N : ℕ} (k : Fin N) (a : (Fin k.val → ℂ) × ℂ)
    (i : Fin N) (hi : k < i) : prefixMap k a i = 0 := by
  have hn : ¬ i < k := not_lt.mpr hi.le
  have he : i ≠ k := ne_of_gt hi
  simp [prefixMap,hn,he]

theorem prefixMap_injective {N : ℕ} (k : Fin N) : Injective (prefixMap k) := by
  intro a b he
  apply Prod.ext
  · funext j
    have h := congrArg (fun v : Fin N → ℂ ↦ v ⟨j.val,lt_trans j.isLt k.isLt⟩) he
    rw [prefixMap_before k a ⟨j.val,lt_trans j.isLt k.isLt⟩ j.isLt,
      prefixMap_before k b ⟨j.val,lt_trans j.isLt k.isLt⟩ j.isLt] at h
    exact h
  · simpa only [prefixMap_last] using congrArg (fun v : Fin N → ℂ ↦ v k) he

/-- Coordinates truncated to the prefix ending at k. -/
def prefixCoordinates {N : ℕ} (k : Fin N) (v : Fin N → ℂ) : (Fin k.val → ℂ) × ℂ :=
  (fun j ↦ v ⟨j.val,lt_trans j.isLt k.isLt⟩, v k)

theorem prefixMap_coordinates {N : ℕ} (k : Fin N) (v : Fin N → ℂ)
    (hv : ∀ i, k < i → v i = 0) : prefixMap k (prefixCoordinates k v) = v := by
  funext i
  by_cases hi : i.val < k.val
  · rw [prefixMap_before _ _ _ hi]
    rfl
  · by_cases he : i = k
    · subst i
      rw [prefixMap_last]
      rfl
    · have hki : k < i := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm he)
      rw [prefixMap_after _ _ _ hki, hv i hki]

/-- The induced closed embedding of the k-dimensional projective coordinate space. -/
def projectivePrefix {N : ℕ} (k : Fin N) :
    ℙ ℂ ((Fin k.val → ℂ) × ℂ) → ℙ ℂ (Fin N → ℂ) :=
  Projectivization.map (prefixMap k).toLinearMap (prefixMap_injective k)

theorem projectivePrefix_isClosedEmbedding {N : ℕ} (k : Fin N) :
    IsClosedEmbedding (projectivePrefix k) :=
  map_isClosedEmbedding (prefixMap k) (prefixMap_injective k)

end ANNS.Projective
