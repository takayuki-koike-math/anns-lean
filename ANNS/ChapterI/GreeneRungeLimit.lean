module

public import ANNS.ChapterI.GreeneRungeThickening

/-! # Geometric approximation on increasing closed sets and compact-open convergence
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {X : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]

theorem geometric_limit {D : ℕ → Set X} (hm : Monotone D)
    (hx : ∀ x,∃ i,D i ∈ 𝓝 x) (f : ℕ → C(X,ℝ)) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ i,∀ x ∈ D i,|f (i+1) x - f i x| < ε/4 * (1/2:ℝ)^i) :
    ∃ g : C(X,ℝ),Tendsto f atTop (𝓝 g) ∧ ∀ x ∈ D 0,|g x - f 0 x| < ε := by
  have hb (i : ℕ) (x : X) (hi : x ∈ D i) (j : ℕ) :
      dist (f (j+i) x) (f (j+1+i) x) ≤ (ε/4 * (1/2:ℝ)^i) * (1/2:ℝ)^j := by
    rw [dist_comm,Real.dist_eq,show j+1+i = j+i+1 by omega,mul_assoc,← pow_add,add_comm i j]
    exact (he (j+i) x (hm (by omega) hi)).le
  have hc (x : X) : CauchySeq (fun j ↦ f j x) := by
    obtain ⟨i,hi⟩ := hx x
    apply (cauchySeq_shift i).mp
    exact cauchySeq_of_le_geometric (1/2) _ (by norm_num) (hb i x (mem_of_mem_nhds hi))
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hc x)
  have hd (i : ℕ) (x : X) (hi : x ∈ D i) :
      dist (g x) (f i x) ≤ ε/2 * (1/2:ℝ)^i := by
    have h := dist_le_of_le_geometric_of_tendsto (1/2) (ε/4 * (1/2:ℝ)^i)
      (f := fun j ↦ f (j+i) x) (by norm_num) (hb i x hi)
      ((tendsto_add_atTop_iff_nat i).mpr (hg x)) 0
    rw [dist_comm,zero_add,pow_zero,mul_one] at h
    exact h.trans_eq (by ring)
  have hu : TendstoLocallyUniformly (fun i x ↦ f i x) g atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro δ hδ x
    obtain ⟨i,hi⟩ := hx x
    have hl : Tendsto (fun j : ℕ ↦ ε/2 * (1/2:ℝ)^j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (ε/2)
    refine ⟨_,hi,?_⟩
    filter_upwards [eventually_ge_atTop i,hl.eventually (gt_mem_nhds hδ)] with j hj h
    exact fun y hy ↦ (hd j y (hm hj hy)).trans_lt h
  refine ⟨⟨g,hu.continuous (Eventually.of_forall fun i ↦ (f i).continuous).frequently⟩,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr hu,fun x h ↦ ?_⟩
  rw [← Real.dist_eq]
  exact (hd 0 x h).trans_lt (by simpa using half_lt_self hε)

end ANNS.GreeneWu
