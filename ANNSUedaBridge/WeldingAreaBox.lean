module

public import ANNSUedaBridge.WeldingBoundaryWeyl
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # ANNS III.3.11. Area integrals and the null horizontal seam. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

def box (r a b : ℝ) : Set ℂ := Complex.reProdIm (Ioc (-r) r) (Ioc a b)

theorem box_mem : z ∈ box r p q ↔ z.re ∈ Ioc (-r) r ∧ z.im ∈ Ioc p q := Iff.rfl

theorem box_measurable (r p q : ℝ) : MeasurableSet (box r p q) :=
  (measurableSet_Ioc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ioc.preimage Complex.continuous_im.measurable)

theorem seam_null : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  rw [ae_iff]
  have m := Complex.volume_preserving_equiv_real_prod
  have w : {z : ℂ | ¬ z.im ≠ 0} =
      Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {(0:ℝ)}) := by
    ext; simp
  rw [w,m.measure_preimage ((MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet)]
  change ((volume : Measure ℝ).prod volume) _ = 0
  rw [Measure.prod_prod,measure_singleton,mul_zero]

theorem area_box (b : IntegrableOn G (box r p q)) (hr : 0 ≤ r) (k : p ≤ q) :
    (∫ z in box r p q, G z) =
      ∫ x : ℝ in -r..r, ∫ y : ℝ in p..q, G (x + y * I) := by
  let e := Complex.measurableEquivRealProd.symm
  have m := Complex.volume_preserving_equiv_real_prod.symm
  have s : e ⁻¹' box r p q = Ioc (-r) r ×ˢ Ioc p q := rfl
  have i := (m.integrableOn_comp_preimage e.measurableEmbedding).mpr b
  have u := (m.restrict_preimage (box_measurable r p q)).integral_comp e.measurableEmbedding G
  rw [← u]
  change (∫ z in e ⁻¹' box r p q, (G ∘ e) z) = _
  change IntegrableOn (G ∘ e) (e ⁻¹' box r p q) at i
  rw [s] at i ⊢
  change (∫ z in (Ioc (-r) r ×ˢ Ioc p q), (G ∘ e) z ∂(volume.prod volume)) = _
  change IntegrableOn (G ∘ e) _ (volume.prod volume) at i
  rw [setIntegral_prod _ i,intervalIntegral.integral_of_le (neg_le_self hr)]
  apply integral_congr_ae
  filter_upwards with x
  rw [intervalIntegral.integral_of_le k]
  apply integral_congr_ae
  filter_upwards with y
  rw [comp_apply]
  congr 1
  apply Complex.ext <;> simp [e]

end Welding
end
end ANNS.ChapterIII.Dynamics
