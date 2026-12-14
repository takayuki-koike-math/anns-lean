module

public import ANNS.ChapterI.ShellSwap

/-! # ANNS Mini-Exercise I.9.6 · semipositivity and uniqueness of subharmonic representatives
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}
open scoped ContDiff Laplacian
open Radial TopologicalSpace
variable {Ω : Opens ℂ}

namespace Radial

theorem cut_pair {K : Set ℂ} {ψ : ℂ → ℝ} (h : tsupport ψ ⊆ K) :
    (∫ x,K.indicator v x * ψ x) = ∫ x,v x * ψ x := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ K
  · simp [hx]
  simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from fun e ↦ hx (h e))]

theorem positive (hv : LocallyIntegrableOn v Ω) (hu : Represents Ω v u) :
    SemiPositive Ω v := by
  apply (semiPositive_iff hv).mpr
  intro φ hφ
  obtain ⟨R,hR,hs⟩ := φ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    Ω.isOpen φ.tsupport_subset
  let K := cthickening R (tsupport φ)
  have hk : IsCompact K := φ.hasCompactSupport.isCompact.cthickening
  have hi : Integrable (K.indicator v) :=
    (hv.integrableOn_compact_subset hs hk).integrable_indicator hk.measurableSet
  have h0 : tsupport φ ⊆ K := fun x hx ↦ mem_cthickening_of_dist_le x x R _
    hx (by simpa using hR.le)
  have hd : HasCompactSupport (Δ (⇑φ)) := φ.hasCompactSupport.isCompact.of_isClosed_subset
    (isClosed_tsupport _) (tsupport_lap φ.contDiff)
  rw [← cut_pair ((tsupport_lap φ.contDiff).trans h0)]
  apply ge_of_tendsto (smooth_pairing hi (lap_smooth φ.contDiff).continuous hd)
  filter_upwards [small_gap R hR] with a ha
  rw [smooth_swap ha.1 hi φ.contDiff φ.hasCompactSupport]
  refine mul_nonneg (inv_nonneg.mpr (mass_pos ha.1).le) (integral_nonneg ?_)
  intro y
  dsimp only [Pi.zero_apply]
  by_cases hy : y ∈ tsupport φ
  · have he : disk (4*a) y ⊆ K := fun x hx ↦
      mem_cthickening_of_dist_le x y R _ hy ((mem_closedBall.mp hx).trans ha.2.le)
    have h : a ≤ 4*a := by linarith [ha.1]
    have H := (tsupport_lap (gap_smooth ha.1 (ha.1.trans_le h) y)).trans
      ((gap_support ha.1 h y).trans he)
    rw [cut_pair H]
    exact mul_nonneg (positive_on_gap hv hu ha.1 h (he.trans hs)) (hφ y)
  · simp [image_eq_zero_of_notMem_tsupport hy]

end Radial

/-- Both implications of I.9.6. No connectedness is needed. -/
theorem mini_exercise_9_6 (hv : LocallyIntegrableOn v Ω) :
    (∃ u,Represents Ω v u) ↔ SemiPositive Ω v := by
  constructor
  · rintro ⟨u,h⟩
    exact Radial.positive hv h
  · exact fun h ↦ ⟨_,Radial.representative hv h⟩

/-- Literal uniqueness, with the representative regarded as a function on Ω. -/
theorem mini_exercise_9_6_existsUnique (hv : LocallyIntegrableOn v Ω) (h : SemiPositive Ω v) :
    ∃! w : Ω → WithBot ℝ,∃ u,Represents Ω v u ∧ w = fun x : Ω ↦ u (x:ℂ) := by
  obtain ⟨u,hu⟩ := (mini_exercise_9_6 hv).mpr h
  refine ⟨_,⟨u,hu,rfl⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact funext fun x ↦ hg.unique hu x.property

end ANNS.OneVariable
