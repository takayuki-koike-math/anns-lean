module

public import ANNS.ChapterIII.TransportRegular
public import ANNS.ChapterIII.CurrentLelongNumber

/-! # ANNS III.2.103. Additivity of coefficient currents including polar sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}


open LelongNumber
variable {S T : CoeffCurrent Ω}

theorem Potential.add (hu : Potential Ω u) (hv : Potential Ω v) :
    Potential Ω (u+v) := by
  apply of_dense (hu.psh.add hv.psh Ω.isOpen)
  refine dense_finite (μ := MeasureTheory.volume) Ω.isOpen ?_
  filter_upwards [hu.finite,hv.finite] with z hz hz'
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hz
  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp hz'
  rw [Pi.add_apply,← ha,← hb,← WithBot.coe_add]
  exact WithBot.coe_ne_bot

theorem regular_add (hu : Potential Ω u) (hv : Potential Ω v) :
    regular MeasureTheory.volume Ω (lift (realValue (u+v))) =
      regular MeasureTheory.volume Ω (lift (realValue u)) +
        regular MeasureTheory.volume Ω (lift (realValue v)) := by
  apply ContinuousLinearMap.ext
  intro φ
  have hi : LocallyIntegrableOn (lift (realValue u)) Ω MeasureTheory.volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp hu.integrable
  have hj : LocallyIntegrableOn (lift (realValue v)) Ω MeasureTheory.volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp hv.integrable
  rw [regular_integral (hu.add hv).integrable,add_apply,regular_integral hu.integrable,
    regular_integral hv.integrable,← integral_add
      (regular_integrable MeasureTheory.volume hi φ).integrableOn
      (regular_integrable MeasureTheory.volume hj φ).integrableOn]
  apply integral_congr_ae
  filter_upwards [hu.repr.ae,hv.repr.ae] with z hz hz'
  change ((realValue (u+v) z : ℝ) : ℂ) * φ z = (realValue u z : ℂ) * φ z + (realValue v z : ℂ) * φ z
  have he : realValue (u+v) z = realValue u z + realValue v z := by
    change WithBot.unbotD 0 (u z + v z) = _
    rw [hz,hz']
    simp only [Plane.ofReal,← WithBot.coe_add,WithBot.unbotD_coe]
  rw [he,Complex.ofReal_add,add_mul]

theorem current_add (hu : Potential Ω u) (hv : Potential Ω v) :
    current Ω (u+v) = current Ω u + current Ω v := by
  rw [current,current,current,hessianCurrent,hessianCurrent,hessianCurrent,regular_add hu hv,
    TensorProduct.add_tmul,map_add,map_add,smul_add]

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
