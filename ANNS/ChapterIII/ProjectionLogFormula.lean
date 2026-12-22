module

public import ANNS.ChapterIII.ChartLogarithm

/-! # ANNS III.2.99. The full integral identity on every transverse projection test -/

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

open Principal Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation

variable {h a C K} {q : R.space} {f : Sections R.space ⊤}

open Bidegree.MeasureCoefficients Hypersurface
variable {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

def logDistribution (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (q : R.space) (f : Sections R.space ⊤) :=
  Bidegree.regular volume (domain h a q) (lift (realLog (localValue h a q f)))

theorem projection_log (hf : NonvanishingGerms (Along.Family.ofSection R f))
    (ht : IsDivisorIntegral h a C K (zeroDivisor h hf) T₀)
    (β : H n ≃L[ℂ] ℂ × H (n-1)) (φ : Bidegree.Test (domain h a q))
    {g : Test h a C K ((n-1)*2)} (hg : Horizontal h a C K q (proj β) φ g) :
    ((factor β : ℝ) : ℂ) *
      Positivity.value (matrixOf (entries (logDistribution h a q f)) φ) (dir β) =
      (Real.pi:ℂ) * T₀ g := by
  have hi : LocallyIntegrableOn (lift (realLog (localValue h a q f))) (domain h a q) volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp (log_rep (a := a) hf q).1
  have hs := (slice_integral β hf ht φ.tsupport_subset hg).2
  rw [entry_value,logDistribution,Bidegree.regular_apply volume hi,
    ← fubini β (Bidegree.regular_integrable volume hi (contractTest (dir β) φ)),hs,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ordinary_slices hf ht q (proj β)] with y hy
  simpa only [Complex.real_smul,Hypersurface.lift] using line_integral β hf hy φ

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
