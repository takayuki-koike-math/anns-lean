module

public import ANNS.ChapterIII.ComplexSliceTest

/-! # ANNS III.2.99. Fubini for any complex splitting, with the Haar volume conversion recorded -/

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

def affine : (ℂ × Model p) ≃L[ℝ] H n :=
  ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (Atlas.Paired.join p)).trans (β.symm.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv

theorem affine_apply (z : ℂ × Model p) : affine β z = slice β z.2 z.1 := rfl

def factor : NNReal :=
  let : (volume : Measure (ℂ × Model p)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let := (affine β).isAddHaarMeasure_map volume
  Measure.addHaarScalarFactor (Measure.map (affine β) volume) volume

theorem factor_pos : 0 < factor β := by
  let : (volume : Measure (ℂ × Model p)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let := (affine β).isAddHaarMeasure_map volume
  exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

theorem map_volume : Measure.map (affine β) volume = factor β • volume := by
  let : (volume : Measure (ℂ × Model p)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let := (affine β).isAddHaarMeasure_map volume
  exact Measure.isAddLeftInvariant_eq_smul _ _

theorem fubini {g : H n → ℂ} (hg : Integrable g volume) :
    (∫ y, ∫ t, g (slice β y t)) =
      (((factor β : ℝ) : ℂ)) * ∫ z,g z := by
  have he := (affine β).toHomeomorph.measurableEmbedding
  have hi : Integrable (g ∘ affine β) volume := by
    apply he.integrable_map_iff.mp
    change Integrable g (Measure.map (affine β) volume)
    rw [map_volume]
    exact hg.smul_measure_nnreal
  have ha : (∫ z,g z ∂Measure.map (affine β) volume) = ∫ w,g (affine β w) :=
    he.integral_map _
  rw [map_volume,integral_smul_nnreal_measure] at ha
  exact (integral_prod_symm (g ∘ affine β) hi).symm.trans
    (ha.symm.trans Complex.real_smul)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
