module

public import ANNS.ChapterIII.StrongScalarTests

/-! # ANNS III.2.103. Comparison with a chart trace at points with large cutoff -/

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

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped ComplexOrder


open ChartScalarReconstruction
open scoped Manifold

theorem control_trace (f g : Test h a C K (p*2)) {q : R.space}
    (hx : x ∈ (a.coord q).source) {r M : ℝ} (hr : M ≤ r)
    (hf : ∀ L : H p →L[ℂ] H n,‖localForm h a C f.val q (a.coord q x)
      (fun i ↦ L (Frame.paired p i))‖ ≤ M * Frame.J L)
    (hg : localForm h a C g.val q (a.coord q x) =
      (r:ℂ) • Frame.realize (p*2) (Frame.traceForm p n)) : Controls h a C K p f g x := by
  intro L
  rw [change_point h a C f.val hx,change_point h a C g.val hx,hg]
  let D := (changeAt h a x q).comp L
  change _ ≤ ((r:ℂ) • Frame.realize (p*2) (Frame.traceForm p n)
    (fun i ↦ D (Frame.paired p i))).re
  rw [smul_eq_mul,Frame.trace_value,← Complex.ofReal_mul,Complex.ofReal_re]
  exact (hf D).trans (mul_le_mul_of_nonneg_right hr (Frame.J_nonneg _))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
