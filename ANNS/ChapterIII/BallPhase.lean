module

public import ANNS.ChapterIII.PshLocalization

/-! # ANNS III.2.82. Unit complex scalars preserve any additive Haar normalization and all centered balls. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V : Set E} {f g : E → WithBot ℝ} {u v : E → ℝ} {x y a : E} {r b : ℝ}

open TopologicalSpace

def unitBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    PositiveCompacts E := by
  let := FiniteDimensional.proper ℂ E
  exact ⟨⟨closedBall 0 1,isCompact_closedBall _ _⟩,⟨0,mem_interior_iff_mem_nhds.mpr
    (closedBall_mem_nhds _ zero_lt_one)⟩⟩

def unitAction (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : ℂ) (hw : ‖w‖ = 1) :
    E ≃L[ℂ] E where
  toFun x := w • x
  invFun x := w⁻¹ • x
  left_inv x := inv_smul_smul₀ (norm_ne_zero_iff.mp (hw ▸ one_ne_zero)) x
  right_inv x := smul_inv_smul₀ (norm_ne_zero_iff.mp (hw ▸ one_ne_zero)) x
  map_add' x y := smul_add w x y
  map_smul' c x := smul_comm w c x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

theorem phase_preserves (μ : Measure E) [μ.IsAddHaarMeasure] {w : ℂ} (hw : ‖w‖ = 1) :
    MeasurePreserving (fun x : E ↦ w • x) μ μ := by
  let e := unitAction E w hw
  have he := e.continuous.measurable
  let := FiniteDimensional.proper ℂ E
  let := e.isAddHaarMeasure_map μ
  refine ⟨he,?_⟩
  change Measure.map e μ = μ
  have hK : e ⁻¹' (unitBall E : Set E) = unitBall E := by
    ext x
    change w • x ∈ closedBall 0 1 ↔ x ∈ closedBall 0 1
    simp only [mem_closedBall_zero_iff,norm_smul,hw,one_mul]
  exact (Measure.addHaarMeasure_unique (Measure.map e μ) (unitBall E)).trans (by
    rw [Measure.map_apply he (show MeasurableSet (unitBall E : Set E) from isClosed_closedBall.measurableSet),hK]
    exact (Measure.addHaarMeasure_unique μ (unitBall E)).symm)

theorem phase_ball (μ : Measure E) [μ.IsAddHaarMeasure] {w : ℂ} (hw : ‖w‖ = 1)
    (a : E) (r : ℝ) (u : E → ℝ) :
    ∫ v in ball (0:E) r, u (a + w • v) ∂μ = ∫ x in ball a r, u x ∂μ := by
  have hp := (measurePreserving_add_left μ a).comp (phase_preserves μ hw)
  have he : MeasurableEmbedding (fun v : E ↦ a + w • v) :=
    ((unitAction E w hw).toHomeomorph.trans (Homeomorph.addLeft a)).measurableEmbedding
  have h := hp.setIntegral_preimage_emb he u (ball a r)
  have hs : (fun v : E ↦ a + w • v) ⁻¹' ball a r = ball 0 r := by
    ext x
    simp [mem_ball,dist_eq_norm,norm_smul,hw]
  change (∫ v in (fun v : E ↦ a + w • v) ⁻¹' ball a r, u (a + w • v) ∂μ) = _ at h
  rwa [hs] at h

end ANNS.ChapterIII.Plurisubharmonic
