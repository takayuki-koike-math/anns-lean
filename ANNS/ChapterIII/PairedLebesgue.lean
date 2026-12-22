module

public import ANNS.ChapterIII.UnitPolycube
public import ANNS.ChapterIII.PulledVolume

/-! # ANNS III.2.100. Paired real coordinates preserve the Euclidean volume, also in dimension zero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

open Lelong Atlas.Paired
open scoped ENNReal

theorem paired_lebesgue (p : ℕ) :
    MeasurePreserving (Atlas.Paired.join p) MeasureTheory.volume MeasureTheory.volume := by
  let e := Atlas.Paired.join p
  let μ := Measure.map e MeasureTheory.volume
  let := e.isAddHaarMeasure_map MeasureTheory.volume
  let r := Measure.addHaarScalarFactor μ MeasureTheory.volume
  have he : μ = r • MeasureTheory.volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hc : μ (cube p) = 1 := by
    have h : e.toHomeomorph ⁻¹' cube p = univ.pi (fun _ ↦ Icc (0:ℝ) 1) :=
      Set.ext fun z ↦ join_cube z
    rw [show μ _ = _ from e.toHomeomorph.measurableEmbedding.map_apply MeasureTheory.volume
      (cube p),h,volume_pi,Measure.pi_pi]
    simp
  rw [he] at hc
  change (r : ℝ≥0∞) * MeasureTheory.volume (cube p) = 1 at hc
  rw [cube_measure,mul_one] at hc
  have hr : r = 1 := by exact_mod_cast hc
  exact ⟨e.continuous.measurable,by change μ = _; rw [he,hr,one_smul]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
