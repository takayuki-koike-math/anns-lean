module

public import ANNS.ChapterIII.MultiplierModels

/-! # ANNS III.2.133. The full normal-crossing ideal, including zero coefficients -/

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

open Hardy VanishingOrder
open Oka (HolGerm)
open scoped ENat
variable {ι : Type} [Fintype ι] {γ : ι → ℝ} {φ : (ι → ℂ) → EReal}

theorem normal_crossing_ideal (hγ : ∀ i, 0 ≤ γ i)
    (hb : BoundedOff φ (prodLog γ) offPlanes) :
    {f : HolGerm (W ι) | Near volume φ (Restriction f) 0} =
      (Ideal.span {monomial (fun j ↦ ⌊γ j⌋₊)} : Ideal (HolGerm (W ι))) := by
  ext f
  change Near volume φ (Restriction f) 0 ↔ f ∈ Ideal.span _
  rw [normal_crossings hγ (restriction_analytic f) hb, germ_restriction, Ideal.mem_span_singleton]
  constructor
  · exact fun h ↦ monomial_dvd (α := fun j ↦ ⌊γ j⌋₊) h
  rintro ⟨g,rfl⟩ j
  rw [emultiplicity_mul (axis_prime j), monomial_exponent]
  exact le_self_add

theorem normal_crossing_factorization {f : (ι → ℂ) → ℂ}
    (hγ : ∀ i, 0 ≤ γ i) (hf : AnalyticAt ℂ f 0)
    (hb : BoundedOff φ (prodLog γ) offPlanes) (h : Near volume φ f 0) :
    ∃ g : (ι → ℂ) → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ v in 𝓝 0, f v = (∏ j, v j ^ ⌊γ j⌋₊) * g v :=
  remove_all (γ := γ) hf ((normal_crossings hγ hf hb).mp h)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
