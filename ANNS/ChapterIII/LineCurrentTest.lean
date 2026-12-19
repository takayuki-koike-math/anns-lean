module

public import ANNS.ChapterIII.DisintegrateLines

/-! # ANNS III.2.99. One-variable logarithm on a generic slice of a manifold chart -/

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

open Principal

variable {F : Along.Family R} {P Q : Component R}

variable {h a C K} {q : R.space}
    (β : H n ≃L[ℂ] ℂ × H (n-1))
    {f : Sections R.space ⊤} {y : Model (n-1)} {t : ℂ}

open Plurisubharmonic.Representation
open scoped Laplacian

def realLog (f : H n → ℂ) (z : H n) := Real.log (‖f z‖^2)

theorem line_integral (hf : NonvanishingGerms (Along.Family.ofSection R f))
    (hy : OrdinarySlice h a q (proj β) (Along.Family.ofSection R f) y)
    (φ : Bidegree.Test (domain h a q)) :
    (∫ t, realLog (localValue h a q f) (slice β y t) • contractTest (dir β) φ (slice β y t)) =
      (Real.pi:ℂ) * OneVariable.sumDirac (localValue h a q f ∘ slice β y) (φ ∘ slice β y) := by
  have hs (z) (hz : z ∈ tsupport (φ ∘ slice β y)) :
      slice β y z ∈ (a.coord q).target := φ.tsupport_subset (tsupport_slice β y φ hz)
  have hc : ContDiff ℝ ∞ (φ ∘ slice β y) :=
    φ.contDiff.comp (contDiff_iff_contDiffAt.mpr fun z ↦
      ((slice_analytic β y z).restrictScalars (𝕜 := ℝ)).contDiffAt)
  have he := line_log hc (compact_slice β y φ)
    (f := localValue h a q f ∘ slice β y)
    (fun z hz ↦ (analytic_value h a q f _ (hs z hz)).comp (slice_analytic β y z))
    (fun z hz ↦ OrdinarySlice.finite β hf hy (hs z hz))
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [← mul_assoc,← he,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only
    rw [lap_slice β φ y t,realLog,Function.comp_apply,Complex.real_smul,Complex.real_smul]
    ring)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
