module

public import ANNS.ChapterIII.LocalDivisorSlices
public import ANNS.ChapterIII.DivisorMetricCurrent

/-! # ANNS III.2.139–140. The Lelong–Poincaré identity for local equations and the global divisor current -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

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

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5700

namespace LocalFormula

variable {h a C K} {q : R.space} {Ω : Opens (H n)} {g : R.space → ℂ}

variable (c : OnChart h a q F Ω g) (β : H n ≃L[ℂ] ℂ × H (n-1))
    {y : Model (n-1)} {t : ℂ}

open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open Bidegree.MeasureCoefficients Hypersurface OneOne
open scoped Laplacian TensorProduct
variable {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

include c in
theorem line_integral (hf : NonvanishingGerms F)
    (hy : OrdinarySlice h a q (proj β) F y)
    (φ : Bidegree.Test Ω) :
    (∫ t, realLog (localFn h a q g) (slice β y t) • contractTest (dir β) φ (slice β y t)) =
      (Real.pi:ℂ) * OneVariable.sumDirac (localFn h a q g ∘ slice β y) (φ ∘ slice β y) := by
  have hs (z) (hz : z ∈ tsupport (φ ∘ slice β y)) :
      slice β y z ∈ Ω := φ.tsupport_subset (tsupport_slice β y φ hz)
  have hc : ContDiff ℝ ∞ (φ ∘ slice β y) :=
    φ.contDiff.comp (contDiff_iff_contDiffAt.mpr fun z ↦
      ((slice_analytic β y z).restrictScalars (𝕜 := ℝ)).contDiffAt)
  have he := line_log hc (compact_slice β y φ)
    (f := localFn h a q g ∘ slice β y)
    (fun z hz ↦ (c.analytic _ (hs z hz)).comp (slice_analytic β y z))
    (fun z hz ↦ finite_slice c β hf hy (hs z hz))
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [← mul_assoc,← he,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only
    rw [lap_slice β φ y t,realLog,Function.comp_apply,Complex.real_smul,Complex.real_smul]
    ring)

include c in
theorem projection_log (hf : NonvanishingGerms F)
    (ht : IsDivisorIntegral h a C K (zeroDivisor h hf) T₀)
    (φ : Bidegree.Test Ω)
    {w : Test h a C K ((n-1)*2)} (hg : Horizontal h a C K q (proj β) φ w) :
    ((factor β : ℝ) : ℂ) *
      Positivity.value (matrixOf (entries (DivisorMetric.potential Ω (realLog (localFn h a q g)))) φ) (dir β) =
      (Real.pi:ℂ) * T₀ w := by
  have hi : LocallyIntegrableOn (lift (realLog (localFn h a q g))) Ω volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp (regular c hf).log_L1
  have hs := (slice_integral c β hf ht φ.tsupport_subset hg).2
  rw [entry_value,DivisorMetric.potential,Bidegree.regular_apply volume hi,
    ← fubini β (Bidegree.regular_integrable volume hi (contractTest (dir β) φ)),hs,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ordinary_slices hf ht q (proj β)] with y hy
  simpa only [Complex.real_smul,Hypersurface.lift] using line_integral c β hf hy φ


end LocalFormula

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
