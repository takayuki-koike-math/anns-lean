module

public import ANNS.ChapterIII.MultiplierSheaf

/-! # ANNS III.2.133. Bounded real changes to an extended weight preserve local integrability -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ ψ : X → EReal} {f g : X → ℂ} {x : X} {U V : Opens X}

theorem Near.lower {C : ℝ} (h : Near μ φ f x)
    (he : ∀ᶠ y in 𝓝 x, ∃ a : ℝ, ψ y = φ y + a ∧ -a ≤ C) : Near μ ψ f x := by
  apply h.dominate (C := Real.exp C)
  filter_upwards [he] with y hy
  obtain ⟨a,ha,hle⟩ := hy
  rw [density,density,ha,EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    sub_eq_add_neg,EReal.exp_add,← EReal.coe_neg,EReal.exp_coe,← mul_assoc,mul_comm _ (ENNReal.ofReal (Real.exp (-a)))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)) _

theorem shift {C : ℝ}
    (he : ∀ᶠ y in 𝓝 x, ∃ a : ℝ, ψ y = φ y + a ∧ |a| ≤ C) :
    Near μ ψ f x ↔ Near μ φ f x := by
  constructor
  · intro h
    apply h.lower (C := C)
    filter_upwards [he] with y hy
    obtain ⟨a,ha,hle⟩ := hy
    refine ⟨-a,?_,by rw [neg_neg]; exact (abs_le.mp hle).2⟩
    rw [ha,add_assoc,← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]
  · intro h
    apply h.lower (C := C)
    filter_upwards [he] with y hy
    obtain ⟨a,ha,hle⟩ := hy
    exact ⟨a,ha,neg_le.mp (abs_le.mp hle).1⟩

theorem shift_continuous {u : X → ℝ} (hu : ContinuousAt u x)
    (he : ∀ᶠ y in 𝓝 x, ψ y = φ y + u y) :
    Near μ ψ f x ↔ Near μ φ f x := by
  apply shift (C := |u x| + 1)
  filter_upwards [he, hu.abs.eventually (gt_mem_nhds (lt_add_one _))] with y hy h
  exact ⟨u y,hy,h.le⟩

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
