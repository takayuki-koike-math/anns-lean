module

public import ANNS.ChapterIII.RealSubmean
public import ANNS.ChapterIII.TruncatedFunction
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # ANNS III.2.85. Jensen on the parameter circle, including the equality with coordinatewise circle averages. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Jensen

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {f : E → WithBot ℝ} {a v : E} {r : ℝ}
  {ι : Type} [Fintype ι] {χ : (ι → ℝ) → ℝ} {F : ι → E → WithBot ℝ}

theorem circle_average {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (g : ℂ → D) (r : ℝ) :
    circleAverage g 0 r = ⨍ t in Ioc 0 (2*π), g (circleMap 0 r t) := by
  rw [circleAverage_def,intervalIntegral.integral_of_le (by positivity),setAverage_eq,
    Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity)]

theorem circle {G : ℂ → ι → ℝ} (hc : ConvexOn ℝ univ χ)
    (hi : ∀ i,CircleIntegrable (fun z ↦ G z i) 0 r)
    (hj : CircleIntegrable (χ ∘ G) 0 r) :
    χ (fun i ↦ circleAverage (fun z ↦ G z i) 0 r) ≤ circleAverage (χ ∘ G) 0 r := by
  let W := Ioc (0:ℝ) (2*π)
  let g := fun t : ℝ ↦ G (circleMap 0 r t)
  have h (i : ι) : Integrable (fun t ↦ g t i) (volume.restrict W) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp (hi i)
  have h' : IntegrableOn (χ ∘ g) W :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hj
  have he : (fun i ↦ circleAverage (fun z ↦ G z i) 0 r) = ⨍ t in W, g t := by
    funext i
    rw [circle_average,setAverage_eq,setAverage_eq,Pi.smul_apply,eval_integral h]
  rw [he,circle_average]
  exact hc.map_set_average_le (hc.continuousOn isOpen_univ) isClosed_univ
    (by simp [W,Real.volume_Ioc,Real.pi_pos]) (by rw [show W = Ioc 0 (2*π) from rfl,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (Eventually.of_forall fun _ ↦ trivial) (Integrable.of_eval h) h'

end ANNS.ChapterIII.Plurisubharmonic.Jensen
