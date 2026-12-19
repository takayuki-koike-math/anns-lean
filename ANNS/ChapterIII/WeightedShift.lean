module

public import ANNS.ChapterIII.FamilyByParts
public import ANNS.ChapterIII.PullPotentials

/-! # ANNS III.2.100. A pluriharmonic change of potential preserves induced-volume integrability -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

namespace Piece

variable (P : Piece p n)

theorem real_eq (he : EqOn u (v + Plane.ofReal r) U) {y : H n} (hy : y ∈ U) (hv : v y ≠ ⊥) :
    realValue u y = realValue v y + r y := by
  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp hv
  simp [realValue,he hy,Plane.ofReal,← hb,← WithBot.coe_add]

theorem transferred (hf : MapsTo P.F P.box U) (ha : P.Admissible v)
    (hr : P.L1 r) (he : EqOn u (v + Plane.ofReal r) U) : P.Admissible u := by
  constructor
  · filter_upwards [ha.finite,ae_restrict_mem P.compact.measurableSet] with z hz hm
    intro hn
    simp [he (hf hm),Plane.ofReal,hz hn]
  refine Integrable.congr (Integrable.add ha.integrable hr) ?_
  filter_upwards [ha.finite,ae_restrict_mem P.compact.measurableSet] with z hz hm
  by_cases h : J (P.L z) = 0
  · simp [mass,h]
  rw [Pi.add_apply,mass,mass,mass,real_eq he (hf hm) (hz h),add_mul]

theorem shift_add (hf : MapsTo P.F P.box U) (ha : P.Admissible v)
    (hr : P.L1 r) (he : EqOn u (v + Plane.ofReal r) U) (hu : P.Admissible u)
    (η : Field (Test Ω) n) :
    P.integral hu.integrable η = P.integral ha.integrable η + P.integral hr η := by
  change (∫ z in P.box,P.atPoint (realValue u) η z) =
    (∫ z in P.box,P.atPoint (realValue v) η z) + ∫ z in P.box,P.atPoint r η z
  rw [← integral_add (P.integrable_test ha.integrable η) (P.integrable_test hr η)]
  apply integral_congr_ae
  filter_upwards [ha.finite,ae_restrict_mem P.compact.measurableSet] with z hz hm
  by_cases h : J (P.L z) = 0
  · simp [atPoint,sample_zero _ h]
  simp only [atPoint,real_eq he (hf hm) (hz h),Complex.ofReal_add,mul_add,add_mul]

end Piece

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
