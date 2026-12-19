module

public import ANNS.ChapterIII.PrimeLocalDisplay

/-! # ANNS III.2.103. Negligible sets on almost every translated complex line -/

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

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

open Atlas.Potential
variable {P : Component R} {u : R.space → ℂ} {Ω : Opens (H n)}

variable (β : H n ≃L[ℂ] ℂ × H p)

theorem almost_all_lines {D : H n → Prop} (he : ∀ᵐ z ∂volume,D z) :
    ∀ᵐ y ∂(volume : Measure (Model p)),∀ᵐ t ∂(volume : Measure ℂ),D (slice β y t) := by
  have hq : QuasiMeasurePreserving (affine β) volume volume := by
    refine ⟨(affine β).continuous.measurable.aemeasurable,?_⟩
    rw [map_volume]
    exact Measure.smul_absolutelyContinuous
  have hs := hq.ae he
  have hh : ∀ᵐ z ∂(volume : Measure (Model p)).prod (volume : Measure ℂ),
      D (affine β z.swap) := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs
  exact Measure.ae_ae_of_ae_prod hh

theorem line_finite {v : H n → WithBot ℝ} (hv : PotentialCurrent.Potential Ω v) :
    ∀ᵐ y ∂(volume : Measure (Model p)),∀ᵐ t ∂(volume : Measure ℂ),
      slice β y t ∈ Ω → v (slice β y t) ≠ ⊥ :=
  almost_all_lines β ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hv.finite)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
