module

public import ANNS.ChapterIII.RowCurrentComponents


/-! # ANNS III.2.103, 118. Extension of complex coordinate tests as real degree forms on a manifold -/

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

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold



namespace Localized
open ChartScalarReconstruction Bundle ManifoldPullback OrientedAtlasIntegral ManifoldSimplexCurrents
open Bidegree.Frame Bidegree.Frame.Localization
open scoped TensorProduct ComplexConjugate
set_option maxRecDepth 4096

variable (b : R.space) {Ω Ω' : Opens (H n)} (i : Ω ≤ Lelong.domain h a b)

variable (d : ℕ)

abbrev Tests (Ω : Opens (H n)) := Bidegree.Field (Bidegree.Test Ω) n

def realTest (d : ℕ) (z : H n) : Tests Ω →ₗ[ℂ] Alt n d :=
  (realize d).comp (ev z)

theorem realTest_tmul (z : H n) (φ : Bidegree.Test Ω) (w : Bidegree.Alg n) :
    realTest d z (φ ⊗ₜ[ℂ] w) = φ z • realize d w :=
  congrFun (form_simple (d := d) φ w) z

def ofTest (η : Tests Ω) : Source.Test h a C K d :=
  (Source.extension (r := d) h a C K b i η).choose

theorem ofTest_field (η : Tests Ω) :
    letI := h.hausdorff
    letI := a.charted
    field h a C (ofTest h a C K b i d η).val =
    ChartTest.extend (a.coord b) (fun z ↦ realTest d z η) :=
  (Source.extension (r := d) h a C K b i η).choose_spec

theorem ofTest_off (η : Tests Ω) (hx : x ∉ (a.coord b).source) :
    pointLM h a C K d x (ofTest h a C K b i d η) = 0 := by
  let := h.hausdorff
  let := a.charted
  exact atPoint_zero h a C ((congrFun (ofTest_field h a C K b i d η) x).trans
    (ChartTest.extend_off _ _ hx))

theorem ofTest_on (η : Tests Ω) {z : H n} (hz : z ∈ (a.coord b).target) :
    chartLM h a C K d b z (ofTest h a C K b i d η) = realTest d z η := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  change coordinate (a.coord b) (field h a C (ofTest h a C K b i d η).val) z = _
  rw [ofTest_field]
  exact ChartTest.extend_coord _ (a.orientedCover.smooth b) _ hz

theorem test_ext {f g : Source.Test h a C K d}
    (hf : ∀ x ∉ (a.coord b).source,pointLM h a C K d x f = pointLM h a C K d x g)
    (hg : ∀ z ∈ (a.coord b).target,chartLM h a C K d b z f = chartLM h a C K d b z g) :
    f = g := by
  apply point_ext h a C K
  intro x
  by_cases hx : x ∈ (a.coord b).source
  · apply ContinuousAlternatingMap.ext
    intro v
    exact (change_point h a C f.val hx v).trans
      ((DFunLike.congr_fun (hg _ ((a.coord b).map_source hx)) _).trans
        (change_point h a C g.val hx v).symm)
  exact hf x hx

def extend : Tests Ω →ₗ[ℂ] Source.Test h a C K d where
  toFun := ofTest h a C K b i d
  map_add' η ξ := by
    apply test_ext h a C K b
    · intro x hx
      rw [map_add,ofTest_off _ _ _ _ _ _ _ _ hx,ofTest_off _ _ _ _ _ _ _ _ hx,
        ofTest_off _ _ _ _ _ _ _ _ hx,zero_add]
    intro z hz
    rw [map_add,ofTest_on _ _ _ _ _ _ _ _ hz,ofTest_on _ _ _ _ _ _ _ _ hz,
      ofTest_on _ _ _ _ _ _ _ _ hz,map_add]
  map_smul' c η := by
    apply test_ext h a C K b
    · intro x hx
      rw [map_smul,ofTest_off _ _ _ _ _ _ _ _ hx,ofTest_off _ _ _ _ _ _ _ _ hx]
      apply ContinuousAlternatingMap.ext
      intro v
      exact (mul_zero c).symm
    intro z hz
    rw [map_smul,ofTest_on _ _ _ _ _ _ _ _ hz,ofTest_on _ _ _ _ _ _ _ _ hz,map_smul,RingHom.id_apply]

end Localized

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
