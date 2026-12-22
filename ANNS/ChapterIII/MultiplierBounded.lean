module

public import ANNS.ChapterIII.MultiplierShift

/-! # ANNS III.2.133. Bounded weights give the entire local ring -/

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

open Atlas

theorem near_bounded [IsLocallyFiniteMeasure μ] {C : ℝ}
    (hp : ∀ᶠ y in 𝓝 x, ∃ a : ℝ, φ y = a ∧ |a| ≤ C)
    (hf : ContinuousAt f x) : Near μ φ f x := by
  have he : ∀ᶠ y in 𝓝 x, ∃ a : ℝ, φ y = (0 : EReal) + a ∧ |a| ≤ C := by
    simpa only [zero_add] using hp
  apply (shift (φ := fun _ ↦ 0) (ψ := φ) he).mpr
  have h : Near μ (fun _ ↦ 0) 1 x := by
    obtain ⟨s,hx,ho,hs⟩ := μ.exists_isOpen_measure_lt_top x
    refine ⟨⟨s,ho⟩,hx,?_⟩
    simp only [density,Pi.one_apply,norm_one,one_pow,ENNReal.ofReal_one,
      neg_zero,EReal.exp_zero,one_mul,lintegral_const,Measure.restrict_apply_univ]
    exact hs
  simpa only [mul_one] using h.mul hf

theorem bounded_stalk [IsLocallyFiniteMeasure μ] (A : Atlas X)
    (hφ : Admissible μ φ) {C : ℝ}
    (hp : ∀ᶠ y in 𝓝 x, ∃ a : ℝ, φ y = a ∧ |a| ≤ C) :
    (ideal A hφ).atPoint x = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨U,hx,s,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  exact (at_germ (X := X) (A := A) (U := U) hφ s hx).mpr
    (near_bounded hp (extend_good (X := X) (A := A) (W := U) s hx).continuousAt)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
