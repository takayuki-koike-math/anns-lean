module

public import ANNS.ChapterIII.UnitPolycube

/-! # ANNS III.2.99. The Haar factor equals the squared absolute value of the complex determinant -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

variable (β : H n ≃L[ℂ] ℂ × H p)

open Matrix Positivity OneOne
open scoped Matrix ComplexConjugate ENNReal
variable (b : Fin 1 ⊕ Fin p ≃ Fin n)

theorem factor_det : (factor β : ℝ) =
    Complex.normSq (LinearMap.det (packed β b).toLinearMap) := by
  let W := (packed β b) ⁻¹' cube n
  have he : affine β ⁻¹' W = repack b ⁻¹' cube n := by
    ext z
    change packed β b (affine β z) ∈ cube n ↔ _
    rw [packed_affine]
    rfl
  have h1 : (factor β : ℝ≥0∞) * volume W = 1 := by
    change (factor β • (volume : Measure (H n))) W = _
    rw [← map_volume]
    exact ((affine β).toHomeomorph.measurableEmbedding.map_apply volume W).trans
      ((congrArg volume he).trans (repack_volume b))
  let D := (packed β b).toLinearMap
  have hu : (D.restrictScalars ℝ) '' W = cube n :=
    image_preimage_eq _ (packed β b).surjective
  have h2 := volume.addHaar_image_linearMap (D.restrictScalars ℝ) W
  rw [hu,cube_measure,LinearMap.det_restrictScalars,Algebra.norm_complex_apply,
    abs_of_nonneg (Complex.normSq_nonneg _)] at h2
  have hv := congrArg ENNReal.toReal h1
  have hw := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_one] at hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Complex.normSq_nonneg _),ENNReal.toReal_one] at hw
  exact mul_right_cancel₀ (right_ne_zero_of_mul (hv.trans_ne one_ne_zero)) (hv.trans hw)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
