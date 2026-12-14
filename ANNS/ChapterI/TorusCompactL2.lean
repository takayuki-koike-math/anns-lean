module

public import ANNS.ChapterI.TorusCompactMeasure
public import ANNS.ChapterI.BoundedLpPullback

/-! # I.8.38: actual local L2 convergence from torus L2 convergence

The compact lift is a continuous linear map of L2 spaces, agrees with the
periodic representative almost everywhere, and therefore transports strong
torus convergence to every compact Euclidean set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ENNReal

namespace ANNS.TorusL2

def compactConstant {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) : ℕ :=
  (compact_map_le hK).choose

theorem compact_bound {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    (volume.restrict K).map (quotientMap n) ≤ (compactConstant hK : ℝ≥0∞) • haar n := by
  simpa only [compactConstant,Nat.cast_smul_eq_nsmul] using (compact_map_le hK).choose_spec

def compactLift {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    Space n →L[ℝ] Lp ℂ 2 (volume.restrict K) :=
  BoundedLpPullback.map (quotientMap_continuous n).measurable (by simp) (compact_bound hK)

theorem compactLift_coe {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) (u : Space n) :
    (compactLift hK u : (Fin n → ℝ) → ℂ)=ᵐ[volume.restrict K] lift (u : Torus n → ℂ) :=
  BoundedLpPullback.coe_map (quotientMap_continuous n).measurable (by simp) (compact_bound hK) u

theorem compactLift_tendsto {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {ι : Type*} {l : Filter ι} {u : ι → Space n} {v : Space n} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i ↦ compactLift hK (u i)) l (𝓝 (compactLift hK v)) :=
  ((compactLift hK).continuous.tendsto v).comp hu

end ANNS.TorusL2
