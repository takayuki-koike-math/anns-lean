module

public import ANNS.ChapterIII.LelongPoincareManifold
public import ANNS.ChapterIII.PullPotentials

/-! # ANNS III.2.101. Positive rescaling of a potential and the exact ddc normalization -/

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


open ComplexGeometry.AnalyticGeometry.Integration.Lelong (ddc ddc_identity)
variable {c : ℝ}

theorem scale_bottom (c : ℝ) (a : WithBot ℝ) : scale c a = ⊥ ↔ a = ⊥ := by
  cases a with
  | bot => exact iff_of_true rfl rfl
  | coe b => exact iff_of_false (WithBot.coe_ne_bot (a := c*b)) WithBot.coe_ne_bot

theorem Potential.scaled (hu : Potential Ω u) (hc : 0 < c) :
    Potential Ω (scale c ∘ u) := by
  apply of_dense (hu.psh.scale_pos hc Ω.isOpen)
  simpa only [Function.comp_apply,ne_eq,scale_bottom] using
    (show (Ω : Set (H n)) ⊆ closure {z | u z ≠ ⊥} from hu.dense)

theorem real_scaled (c : ℝ) (u : H n → WithBot ℝ) (x : H n) :
    realValue (scale c ∘ u) x = c * realValue u x := by
  simp only [realValue,Function.comp_apply]
  cases u x <;> simp [scale]

theorem regular_scaled (hu : Potential Ω u) (hc : 0 < c) :
    regular MeasureTheory.volume Ω (lift (realValue (scale c ∘ u))) =
      (c : ℂ) • regular MeasureTheory.volume Ω (lift (realValue u)) := by
  apply ContinuousLinearMap.ext
  intro φ
  have hs : LocallyIntegrableOn (lift (realValue (scale c ∘ u))) Ω MeasureTheory.volume := Complex.ofRealCLM.locallyIntegrableOn_comp (hu.scaled hc).integrable
  have hi : LocallyIntegrableOn (lift (realValue u)) Ω MeasureTheory.volume := Complex.ofRealCLM.locallyIntegrableOn_comp hu.integrable
  rw [regular_apply _ hs,smul_apply,regular_apply _ hi,smul_eq_mul,
    ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro z
  change (realValue (scale c ∘ u) z : ℂ) * _ = _ * ((realValue u z : ℂ) * _)
  rw [real_scaled,Complex.ofReal_mul,mul_assoc]

theorem current_scaled (hu : Potential Ω u) (hc : 0 < c) :
    current Ω (scale c ∘ u) = (c : ℂ) • current Ω u := by
  rw [current,current,hessianCurrent,hessianCurrent,regular_scaled hu hc,
    ← TensorProduct.smul_tmul',map_smul,map_smul,smul_comm]

def factor : ℝ := (2 * Real.pi)⁻¹

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem ddc_potential (hu : Potential Ω u) :
    ddc (regular MeasureTheory.volume Ω (lift (realValue u))) = current Ω (scale factor ∘ u) := by
  rw [ddc_identity,current_scaled hu factor_pos,current,hessianCurrent,smul_smul,
    factor,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
