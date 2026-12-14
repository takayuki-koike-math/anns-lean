module

public import ANNS.ChapterI.RellichLocalization
public import ANNS.ChapterI.CompactHilbertTests

/-! # Rellich compactness from a uniform L² translation bound

No basis, spectral decomposition or global extension operator is needed.
The support and translation estimates need only hold on a dense linear core.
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

namespace ANNS.CompactSobolev
open ConcreteMollifiers L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem rellich {K : Set E} (hK : IsCompact K) {S : Set (Lp ℂ 2 μ)}
    {B C : ℝ} (hC : 0 ≤ C) (hb : ∀ u ∈ S, ‖u‖ ≤ B)
    (hs : ∀ u ∈ S, ∀ᵐ x ∂μ,x ∉ K → u x = 0)
    (ht : ∀ u ∈ S, ∀ v, ‖shift μ v u - u‖ ≤ C * ‖v‖) : TotallyBounded S := by
  apply compact_tests hb
  intro ε hε
  let a := ‖indicatorConstLp 2 hK.measurableSet (hK.measure_lt_top (μ := μ)).ne (1 : ℂ)‖
  have he : 0 < ε/2 := by positivity
  have h₁ : Tendsto (fun k ↦ (C+C) * radius k) atTop (𝓝 0) := by
    simpa using radius_tendsto.const_mul (C+C)
  have h₂ : Tendsto (fun k ↦ radius k * a) atTop (𝓝 0) := by
    simpa using radius_tendsto.mul_const a
  obtain ⟨k,hk,hd⟩ := ((h₁.eventually (gt_mem_nhds he)).and
    (h₂.eventually (gt_mem_nhds he))).exists
  refine ⟨mollifierTest μ k '' K,hK.image (mollifierTest_continuous μ k),radius k,radius_pos k,?_⟩
  intro u hu w hw hh
  have h₃ : ∀ᵐ x ∂μ,x ∉ K → (u-w : Lp ℂ 2 μ) x = 0 := by
    filter_upwards [Lp.coeFn_sub u w,hs u hu,hs w hw] with x hx hy hz ht'
    rw [hx,Pi.sub_apply,hy ht',hz ht',sub_zero]
  have h₄ (v : E) : ‖shift μ v (u-w)-(u-w)‖ ≤ (C+C)*‖v‖ := by
    rw [map_sub,sub_sub_sub_comm,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (ht u hu v) (ht w hw v))
  apply lt_of_le_of_lt (norm_of_tests μ hK _ h₃ (add_nonneg hC hC) h₄ k (radius_pos k).le
    (fun x hx ↦ hh _ (mem_image_of_mem _ hx)))
  exact (add_lt_add hk hd).trans_eq (add_halves ε)

variable {X V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

theorem compact_on_core (j : X → V) (hj : DenseRange j) (T : V →L[ℂ] W)
    (ht : TotallyBounded (T '' (range j ∩ Metric.ball 0 1))) : IsCompactOperator T := by
  let S := T '' (range j ∩ Metric.ball 0 1)
  apply (isCompactOperator_iff_image_ball_subset_compact T.toLinearMap zero_lt_one).mpr
  refine ⟨closure S,isCompact_iff_totallyBounded_isComplete.mpr
    ⟨ht.closure,isClosed_closure.isComplete⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hj.induction_on (p := fun x ↦ x ∈ Metric.ball 0 1 → T x ∈ closure S) v
    (isClosed_imp Metric.isOpen_ball (isClosed_closure.preimage T.continuous))
    (fun x hx ↦ subset_closure ⟨j x,⟨mem_range_self _,hx⟩,rfl⟩) hv

theorem rellich_operator {K : Set E} (hK : IsCompact K)
    (j : X → V) (hj : DenseRange j) (T : V →L[ℂ] Lp ℂ 2 μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ u, ∀ᵐ x ∂μ,x ∉ K → T (j u) x = 0)
    (ht : ∀ u v, ‖shift μ v (T (j u)) - T (j u)‖ ≤ C * ‖j u‖ * ‖v‖) :
    IsCompactOperator T := by
  apply compact_on_core j hj T
  apply rellich μ hK (B := ‖T‖) hC
  · rintro _ ⟨x,⟨_,hx⟩,rfl⟩
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx.le)
  · rintro _ ⟨_,⟨⟨u,rfl⟩,_⟩,rfl⟩
    exact hs u
  · rintro _ ⟨_,⟨⟨u,rfl⟩,hx⟩,rfl⟩ v
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact (ht u v).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hx.le)
      (norm_nonneg _))

end ANNS.CompactSobolev
