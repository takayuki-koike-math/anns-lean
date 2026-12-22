module

public import ANNS.ChapterIII.MultiplierLocal

/-! # ANNS III.2.133. Closure under addition and local multiplication -/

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

def Admissible (μ : Measure X) (φ : X → EReal) : Prop :=
  AEMeasurable (fun y ↦ EReal.exp (-φ y)) μ

theorem Near.mul (hf : Near μ φ f x) (hg : ContinuousAt g x) :
    Near μ φ (g * f) x := by
  have he : ∀ᶠ y in 𝓝 x, ‖g y‖ ^ 2 < ‖g x‖ ^ 2 + 1 :=
    (hg.norm.pow 2).eventually (gt_mem_nhds (lt_add_one _))
  apply hf.dominate (C := ‖g x‖ ^ 2 + 1)
  filter_upwards [he] with y hy
  rw [density,density,Pi.mul_apply,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hy.le) _

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem density_add (φ : X → EReal) (f g : X → ℂ) (y : X) :
    density (f+g) φ y ≤ ENNReal.ofReal 2 * (density f φ y + density g φ y) := by
  rw [density,density,density,← add_mul,← mul_assoc,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [Pi.add_apply]
  nlinarith [norm_add_le (f y) (g y),sq_nonneg (‖f y‖ - ‖g y‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f y) (g y)) 2]

theorem Near.add (hf : Near μ φ f x) (hg : Near μ φ g x)
    (hφ : Admissible μ φ) (hu : x ∈ U) (hc : ContinuousOn f U) :
    Near μ φ (f + g) x := by
  obtain ⟨S,hx,hs⟩ := hf
  obtain ⟨T,hy,ht⟩ := hg
  let W := S ⊓ T ⊓ U
  have hm : AEMeasurable (density f φ) (μ.restrict (W : Set X)) :=
    (((hc.mono (show (W : Set X) ⊆ U from inf_le_right)).aemeasurable
      W.isOpen.measurableSet).norm.pow_const 2).ennreal_ofReal.mul
        (AEMeasurable.restrict hφ)
  refine ⟨W,⟨⟨hx,hy⟩,hu⟩,finite_domination (C := 2)
    (G := fun y ↦ density f φ y + density g φ y) ?_ (Eventually.of_forall (density_add φ f g))⟩
  rw [lintegral_add_left' hm]
  exact ENNReal.add_lt_top.mpr
    ⟨lt_of_le_of_lt (lintegral_mono_set (show (W : Set X) ⊆ S from fun _ h ↦ h.1.1)) hs,
     lt_of_le_of_lt (lintegral_mono_set (show (W : Set X) ⊆ T from fun _ h ↦ h.1.2)) ht⟩

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
