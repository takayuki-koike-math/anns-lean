module

public import ANNS.ChapterIII.NadelDecreasingCurrent
public import ANNS.ChapterIII.NadelSquareTrace
public import ANNS.ChapterIII.LogSumPoles
public import ANNS.ChapterIII.PshLocalIntegrability

/-! # ANNS III.2.134. An isolated logarithmic pole at a freely chosen center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open Plurisubharmonic.PotentialCurrent
open Function

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}



def logAddition (u : H n → WithBot ℝ) (t : ℝ) : H n → WithBot ℝ :=
  u + Plurisubharmonic.scale t ∘ Poles.potential

theorem logAddition_psh [NeZero n] (hu : Psh Ω u) {t : ℝ} (ht : 0 < t) :
    Psh Ω (logAddition u t) := by
  have h : Psh (Ω : Set (H n)) (fun z ↦ Poles.potential z) :=
    Poles.log_sum_psh Ω.isOpen (fun i z ↦ z i)
      (fun i z _ ↦ (ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).analyticAt z)
  exact hu.add (h.scale_pos ht Ω.isOpen) Ω.isOpen

theorem logAddition_eq {t : ℝ} {x : H n} (hx : x ≠ 0) (hf : u x ≠ ⊥) :
    logAddition u t x =
      ((realValue u x + t * Real.log (Strict.square x) : ℝ) : WithBot ℝ) := by
  have hn : Poles.sumSq x ≠ 0 :=
    fun h ↦ hx (funext fun i ↦ Poles.sumSq_zero.mp h i)
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hf
  change u x + Plurisubharmonic.scale t (Poles.potential x) = _
  rw [Poles.potential,ite_eq_right hn,realValue,← ha]
  rfl

theorem logAddition_ae [NeZero n] (hu : Psh Ω u) (hc : IsPreconnected (Ω : Set (H n)))
    (hne : ∃ x ∈ Ω,u x ≠ ⊥) (t : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (H n)),
      logAddition u t x = ((realValue u x + t * Real.log (Strict.square x) : ℝ) : WithBot ℝ) := by
  have ha := (proposition_2_82_L1 volume Ω.isOpen hc hu hne).2.1
  have hz : ∀ᵐ x : H n ∂MeasureTheory.volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [ha,ae_restrict_of_ae hz] with x hx hx'
  exact logAddition_eq hx' hx

end ANNS.ChapterIII.Plurisubharmonic.Representation
