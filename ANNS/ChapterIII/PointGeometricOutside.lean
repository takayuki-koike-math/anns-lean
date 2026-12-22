module

public import ANNS.ChapterIII.PointGeometricValue
public import ANNS.ChapterIII.StrictPrime
public import ANNS.ChapterIII.DivisorCurrentExistence
public import ANNS.ChapterIII.CurvePrimePoints

/-! # ANNS III.2.142, (198)–(199). Evaluation on a prime divisor of a Riemann surface -/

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


open DivisorCurrent Principal CurveIndex
variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure 1)
    (C : Centers h a) (K : CompactExhaustion R.space)


open Lelong Lelong.LocalFormula
variable {Ω : Opens (H 1)} {q : R.space}

theorem on_point_outside (P : Weil.Component R) (hx : x ∈ P.val)
    {T₀ : StrongDual ℂ (Test h a C K (0*2))}
    (ht : IsDivisorIntegral h a C K (single P) T₀)
    (hq : x ∉ (a.coord q).source)
    {S : CoeffCurrent Ω} (hs : ReadsCurrent h a C K T₀ q S)
    (β : H 1 ≃L[ℂ] ℂ × H 0) (φ : Bidegree.Test Ω) :
    2 * rowAction β S φ = 0 := by
  obtain ⟨w,hw⟩ := horizontal_exists h a C K q (proj β) (split_proj β)
    φ φ.contDiff (φ.tsupport_subset.trans hs.target) φ.hasCompactSupport
  rw [← hs.action β φ w hw]
  apply ht.support
  intro z hz
  rw [Modification.single_support,CurveIndex.singleton h ((pure_iff h.chart).mpr a) x P hx,
    mem_singleton_iff] at hz
  exact hw.off _ (hz.symm ▸ hq)


end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry