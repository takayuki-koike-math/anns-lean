module

public import ANNS.ChapterIII.GraphLocalization

/-! # ANNS III.2.107. From a compactly localized pairing to the full weak Green identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


open GraphCore WithLp

variable {V W Z H F G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {P : Pair V W H F} {M : F →L[ℂ] F} {N : H →L[ℂ] H}

/-- No smoothness of the weak data is required. Only the commutator on
smooth tests needs to be small. -/
theorem local_error (hd : DenseRange P.j) (hl : Local P M)
    (m : V → V) (he : ∀ x, P.j (m x) = N (P.j x)) {c : ℝ}
    (hb : ∀ x, ‖M (P.k (P.a x)) - P.k (P.a (m x))‖ ≤ c * ‖P.j x‖)
    {u v w y} (hv : P.Weak u v) (hw : P.dual.Weak w y) :
    ‖⟪M v,w⟫_ℂ - ⟪N u,y⟫_ℂ‖ ≤ c * ‖u‖ * ‖w‖ := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (hd u)
  choose f hf using hs
  rw [show s = P.j ∘ f from funext fun i ↦ (hf i).symm] at ht
  have hL := hl.smooth_limit hv hw ht
  have hR := (N.continuous.tendsto u).comp ht
  refine le_of_tendsto_of_tendsto
    (hL.sub (hR.inner (tendsto_const_nhds (x := y)))).norm
    ((ht.norm.const_mul c).mul_const ‖w‖) (Eventually.of_forall fun i ↦ ?_)
  have hw' : ⟪P.j (m (f i)),y⟫_ℂ = ⟪P.k (P.a (m (f i))),w⟫_ℂ := hw _
  simp only [Function.comp_apply,← he,hw',← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))

def Green (P : Pair V W H F) : Prop :=
  ∀ ⦃u v w y⦄, P.Weak u v → P.dual.Weak w y → ⟪v,w⟫_ℂ = ⟪u,y⟫_ℂ

theorem green_of_cutoffs (hd : DenseRange P.j)
    (M : ℕ → F →L[ℂ] F) (N : ℕ → H →L[ℂ] H) (m : ℕ → V → V)
    (hm : ∀ v, Tendsto (fun i ↦ M i v) atTop (𝓝 v))
    (hn : ∀ u, Tendsto (fun i ↦ N i u) atTop (𝓝 u))
    (hl : ∀ i, Local P (M i)) (he : ∀ i x, P.j (m i x) = N i (P.j x))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hb : ∀ i x, ‖M i (P.k (P.a x)) - P.k (P.a (m i x))‖ ≤ c i * ‖P.j x‖) :
    Green P := by
  intro u v w y hv hw
  have h := le_of_tendsto_of_tendsto
    (((hm v).inner (tendsto_const_nhds (x := w))).sub
      ((hn u).inner (tendsto_const_nhds (x := y)))).norm
    ((hc.mul_const ‖u‖).mul_const ‖w‖)
    (Eventually.of_forall fun i ↦ local_error hd (hl i) (m i) (he i) (hb i) hv hw)
  simp only [zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end ANNS.ChapterIII.Friedrichs
