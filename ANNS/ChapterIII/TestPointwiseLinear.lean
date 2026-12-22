module

public import ANNS.ChapterI.ChartScalarReconstruction
public import ANNS.ChapterIII.StrongTraceForm
public import ANNS.ChapterIII.IntegrationCharacterization
public import ANNS.ChapterIII.IntegrationMeasures

/-! # ANNS III.2.103. Linear operations on the actual compactly supported tests and smoothness in all coordinates -/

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

def pointLM (k : ℕ) (x : R.space) :
    Test h a C K k →ₗ[ℂ] Frame.Alt n k := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  refine ⟨⟨fun f ↦ atPoint h a C f.val x,?_⟩,?_⟩
  · intro f g
    change atPoint h a C (f.val+g.val) x = _
    unfold atPoint localForm coordinate scalarForm
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← SmoothBundle.CoordinateCover.globalEvaluation_apply,map_add,
      ContinuousAlternatingMap.add_apply]
  intro r f
  change atPoint h a C (r • f.val) x = r • atPoint h a C f.val x
  unfold atPoint localForm coordinate scalarForm
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← SmoothBundle.CoordinateCover.globalEvaluation_apply,map_smul,
    ContinuousAlternatingMap.smul_apply]

theorem local_smooth (f : Form h a C k) (q : R.space) :
    ContDiffOn ℝ ∞ (localForm h a C f q) (a.coord q).target := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  exact ChartScalarReconstruction.coordinate_smooth _ (a.orientedCover.smooth q) C f

theorem atPoint_zero {x : R.space} {f : Form h a C k} (hf : field h a C f x = 0) :
    atPoint h a C f x = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  change (field h a C f ((a.coord x).symm (a.coord x x))).compContinuousLinearMap
    (ChartTangentMaps.inverseTangent (a.coord x) (a.coord x x)) = _
  rw [(a.coord x).left_inv (a.mem x),hf]
  rfl

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
