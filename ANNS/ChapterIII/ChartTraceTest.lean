module

public import ANNS.ChapterIII.RationalLelongLevels
public import ANNS.ChapterIII.TestPointwiseLinear
public import ANNS.ChapterIII.TestPointwiseChange

/-! # ANNS III.2.103. Extension by zero of the trace multiplied by a nonnegative scalar cutoff -/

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

theorem gram_test (p : ℕ) (q : R.space) (φ : H n → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hp : ∀ z,0 ≤ φ z)
    (ht : tsupport φ ⊆ (a.coord q).target) (hk : HasCompactSupport φ) :
    ∃ g : Test h a C K (p*2), Strong h a C p g.val ∧
      ∀ z ∈ (a.coord q).target,localForm h a C g.val q z =
        (φ z : ℂ) • Frame.realize (p*2) (Frame.traceForm p n) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let c := a.coord q
  let w := Frame.traceForm p n
  let η (z : H n) := (φ z : ℂ) • Frame.realize (p*2) w
  have he : ContDiff ℝ ∞ η := (Complex.ofRealCLM.contDiff.comp hφ).smul contDiff_const
  have hm : tsupport η ⊆ tsupport φ := by
    apply closure_mono
    intro z hz hz'
    apply hz
    unfold η
    rw [show φ z = 0 from hz',Complex.ofReal_zero]
    exact zero_smul ℂ (Frame.realize (p*2) w)
  have hc := a.orientedCover.smooth q
  obtain ⟨g,hg⟩ := ChartTest.exists_test c hc η C K he.contDiffOn (hm.trans ht)
    (hk.of_isClosed_subset (isClosed_tsupport _) hm)
  have hi (z : H n) (hz : z ∈ c.target) :
      localForm h a C g.val q z = η z := by
    change coordinate c (scalarForm C g.val) z = _
    rw [hg]
    exact ChartTest.extend_coord c hc η hz
  refine ⟨g,?_,hi⟩
  intro x
  by_cases hx : x ∈ c.source
  · have hn := (Positivity.nonneg_iff_coeff _).mpr ⟨_,hp (c x),rfl⟩
    apply point_strong_of_chart h a C (q := q) hx (Frame.strong_smul hn (Frame.strong_trace p n))
    rw [map_smul]
    exact hi _ (c.map_source hx)
  have hz : field h a C g.val x = 0 := (congrFun hg x).trans (ChartTest.extend_off c η hx)
  exact ⟨0,Frame.strong_zero n p,(atPoint_zero h a C hz).trans (map_zero _).symm⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
