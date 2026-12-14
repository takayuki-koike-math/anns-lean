module

public import ANNS.ChapterI.EllipticTopConvergence

/-! # ANNS I.8.30 — compact carriers for moving difference quotients

Small translations simultaneously keep every point of a compact carrier
inside a slightly larger compact subset of the same coordinate domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

variable {n : ℕ} {K L U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}

def stepSize (t : ℕ) : ℝ := 1 / ((t:ℝ)+1)

theorem stepSize_pos (t : ℕ) : 0 < stepSize t := by unfold stepSize; positivity

theorem stepSize_zero : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def stepVector (i : Fin n) (t : ℕ) : Chart n := stepSize t • Pi.basisFun ℝ (Fin n) i

theorem stepVector_zero (i : Fin n) : Tendsto (stepVector i) atTop (𝓝 0) := by
  unfold stepVector
  simpa only [zero_smul] using stepSize_zero.smul_const (Pi.basisFun ℝ (Fin n) i)

def moves (i : Fin n) (F : ℕ → Chart n → ℂ) (t : ℕ) (x : Chart n) : ℂ :=
  F t (stepVector i t + x)

open scoped Pointwise in
theorem moving_carrier (hU : IsOpen U) (hs : K ⊆ U) (hK : IsCompact K) (i : Fin n) :
    ∃ L : Set (Chart n), IsCompact L ∧ L ⊆ U ∧ K ⊆ L ∧
      ∀ᶠ t in atTop, ∀ x ∈ K, ∀ s : ℝ, s ∈ Icc 0 1 → s • stepVector i t + x ∈ L := by
  obtain ⟨r,hr,he⟩ := hK.exists_cthickening_subset_open hU hs
  let L := Metric.closedBall 0 r + K
  have hk : K ⊆ L := fun x hx ↦ ⟨0,by simp [hr.le],x,hx,zero_add x⟩
  have hl : L ⊆ U := by
    rintro _ ⟨v,hv,x,hx,rfl⟩
    apply he
    exact Metric.mem_cthickening_of_dist_le _ x _ _ hx (by simpa [Metric.mem_closedBall] using hv)
  refine ⟨L,(isCompact_closedBall _ _).add hK,hl,hk,?_⟩
  filter_upwards [(stepVector_zero i).eventually (Metric.ball_mem_nhds _ hr)] with t ht x hx s h
  refine ⟨s • stepVector i t,?_,x,hx,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg h.1]
  rw [dist_zero_right] at ht
  exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans ht.le

theorem moving_inside (hU : IsOpen U) (hs : K ⊆ U) (hK : IsCompact K) (i : Fin n) :
    ∃ L : Set (Chart n), IsCompact L ∧ L ⊆ U ∧ K ⊆ L ∧
      ∀ᶠ t in atTop, ∀ x ∈ K, stepVector i t + x ∈ L := by
  obtain ⟨L,hL,hl,hk,he⟩ := moving_carrier hU hs hK i
  exact ⟨L,hL,hl,hk,he.mono fun t ht x hx ↦ by simpa using ht x hx 1 (by simp)⟩

end ANNS.EllipticLocal
