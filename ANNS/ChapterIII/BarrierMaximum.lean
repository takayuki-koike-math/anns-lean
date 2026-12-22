module

public import ANNS.ChapterIII.PuncturedBarrier

/-! # ANNS III.2.90. An upper semicontinuous perturbation on a compact family of fibers. The logarithmic pole excludes the central fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

variable {K : Set (ℂ × H n)}

def tilted (G : H n → ℝ) (ε : ℝ) (p : ℂ × H n) : WithBot ℝ :=
  (G p.2 : WithBot ℝ) + scale ε (logSq id p.1 + (‖p.1‖ ^ 2 : ℝ))

theorem tilted_upper (he : 0 < ε) (hc : ContinuousOn G U) (hi : MapsTo Prod.snd K U) :
    UpperSemicontinuousOn (tilted G ε) K := by
  have h : UpperSemicontinuousOn (fun p : ℂ × H n ↦ logSq id p.1) K :=
    (logSq_upper (f := id) (U := univ) continuous_id.continuousOn).comp
      continuous_fst.continuousOn (mapsTo_univ _ _)
  have hs : UpperSemicontinuousOn
      (fun p : ℂ × H n ↦ (↑(‖p.1‖ ^ 2 : ℝ) : WithBot ℝ)) K :=
    Plane.upper_iff.mpr (continuous_fst.norm.pow 2).continuousOn.upperSemicontinuousOn
  exact upper_add (Plane.upper_iff.mpr (hc.comp continuous_snd.continuousOn hi).upperSemicontinuousOn)
    (upper_scale (upper_add h hs) he)

theorem tilted_zero (G : H n → ℝ) (ε : ℝ) (y : H n) : tilted G ε (0,y) = ⊥ := by
  simp [tilted,logSq,scale]

theorem tilted_real (G : H n → ℝ) (ε : ℝ) (y : H n) (hz : z ≠ 0) :
    tilted G ε (z,y) = (↑(G y + ε * barrier z) : WithBot ℝ) := by
  simp only [tilted,logSq,id_eq,ite_eq_right hz,← WithBot.coe_add,scale,WithBot.map_coe,barrier]

theorem tilted_unit (G : H n → ℝ) (ε : ℝ) (y : H n) (hz : ‖z‖ = 1) :
    tilted G ε (z,y) = (↑(G y + ε) : WithBot ℝ) := by
  rw [tilted_real G ε y (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)),barrier_unit hz,mul_one]

end ANNS.ChapterIII.Plurisubharmonic.Maximum
