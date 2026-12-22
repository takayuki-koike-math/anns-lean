module

public import ANNS.ChapterIII.SiuRadialTest

/-! # ANNS III.2.103. Integrability along the extra variables and the negligible zero slice. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open ANNS.ChapterIII.MetricRegularization
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent ComplexGeometry ComplexGeometry.Slice
open scoped ENNReal
variable {n k : ℕ} {U : Set (H n)} {x y z : H n} {v : H (n+k)}
    {u : H n → WithBot ℝ} {d t : ℝ}
open WeightedIntegral ComplexGeometry.Multiplier
variable {a B : ℝ}

def boxMeasure (n k : ℕ) : Measure (H n × H k) :=
  (volume : Measure (H n)).prod (volume : Measure (H k))

theorem blocks_measure (n k : ℕ) :
    ∃ l : NNReal, (volume : Measure (H (n+k))).map (blocks n k) = l • boxMeasure n k := by
  let := (blocks n k).isAddHaarMeasure_map (volume : Measure (H (n+k)))
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure (H n)) (volume : Measure (H k))
  unfold boxMeasure
  exact ⟨_,Measure.isAddLeftInvariant_eq_smul _ _⟩

theorem last_ae [NeZero k] (n : ℕ) :
    ∀ᵐ v : H (n+k) ∂volume, last n k v ≠ 0 := by
  let L := blocks n k
  have h : MeasurePreserving L volume ((volume : Measure (H (n+k))).map L) :=
    ⟨L.continuous.measurable,rfl⟩
  apply h.quasiMeasurePreserving.ae (p := fun y => y.2 ≠ 0)
  obtain ⟨l,hl⟩ := blocks_measure n k
  dsimp only [L]
  rw [hl,ae_iff]
  have he : {p : H n × H k | ¬ p.2 ≠ 0} = univ ×ˢ ({0} : Set (H k)) := by
    ext; simp
  rw [he,smul_apply,boxMeasure,Measure.prod_prod,measure_singleton,mul_zero,smul_zero]

/-- Use the product Haar measure up to a scalar. No formula for the Jacobian
or for the volume of a polydisc enters the exponent test. -/
theorem last_power [NeZero k] (x : H n) (hc : c < (k:ℝ)) :
    ∃ S ∈ 𝓝 (incl n k x), IntegrableOn
      (fun v => radialPower c ‖last n k v‖) S volume := by
  let L := blocks n k
  let S := ball x 1 ×ˢ ball (0:H k) 1
  have hs : IsOpen S := isOpen_ball.prod isOpen_ball
  have hv : L (incl n k x) ∈ S := by
    change first n k (incl n k x) ∈ ball x 1 ∧ last n k (incl n k x) ∈ ball 0 1
    simp
  refine ⟨L ⁻¹' S,(hs.preimage L.continuous).mem_nhds hv,?_⟩
  let f := fun w : H n × H k => radialPower c ‖w.2‖
  have h : MeasurePreserving L volume ((volume : Measure (H (n+k))).map L) :=
    ⟨L.continuous.measurable,rfl⟩
  change Integrable (f ∘ L) _
  rw [(h.restrict_preimage hs.measurableSet).integrable_comp_emb
    L.toHomeomorph.measurableEmbedding]
  obtain ⟨l,hl⟩ := blocks_measure n k
  dsimp only [L]
  rw [hl,Measure.restrict_smul,boxMeasure,← Measure.prod_restrict]
  apply Integrable.smul_measure_nnreal
  have : IsFiniteMeasure ((volume : Measure (H n)).restrict (ball x 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact Integrable.comp_snd ((power_at_zero (n := k) c zero_lt_one).mpr hc) _

end ANNS.ChapterIII.SiuLevels

