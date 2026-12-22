module

public import ANNS.ChapterIII.RowsAfterRemoval

/-! # ANNS III.2.103. Linearity and extensionality of chart expressions for smooth test fields -/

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

def chartLM (k : ℕ) (q : R.space) (z : H n) :
    Test h a C K k →ₗ[ℂ] Frame.Alt n k := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  refine ⟨⟨fun f ↦ localForm h a C f.val q z,?_⟩,?_⟩
  · intro f g
    change localForm h a C (f.val+g.val) q z = _
    unfold localForm coordinate scalarForm
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← SmoothBundle.CoordinateCover.globalEvaluation_apply,map_add,
      ContinuousAlternatingMap.add_apply]
  intro r f
  change localForm h a C (r • f.val) q z = r • localForm h a C f.val q z
  unfold localForm coordinate scalarForm
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← SmoothBundle.CoordinateCover.globalEvaluation_apply,map_smul,
    ContinuousAlternatingMap.smul_apply]

theorem point_ext {f g : Test h a C K k}
    (hs : ∀ x,pointLM h a C K k x f = pointLM h a C K k x g) : f = g := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  apply Subtype.ext
  apply scalarForm_injective C
  funext x
  let c := a.coord x
  have hc := a.orientedCover.smooth x
  rw [← section_coordinate c hc (scalarForm C f.val) (a.mem x),
      ← section_coordinate c hc (scalarForm C g.val) (a.mem x)]
  exact congrArg (fun v : Frame.Alt n k ↦ v.compContinuousLinearMap
    (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) c x)) (hs x)

theorem strong_in_chart {f : Test h a C K k} (hf : Strong h a C p f.val) (q : R.space)
    (z : H n) (hz : z ∈ (a.coord q).target) :
    ∃ w : Alg n,StrongAt p w ∧ localForm h a C f.val q z = Frame.realize k w := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let x := (a.coord q).symm z
  obtain ⟨w,hw,he⟩ := hf x
  let d := (a.coord q).symm.trans (a.coord x)
  have hd : z ∈ d.source := ⟨hz,a.mem x⟩
  have ht : DifferentiableAt ℂ d z := by
    have h' := (a.analytic (p := q) (q := x) ⟨(a.coord q).map_target hz,a.mem x⟩).differentiableAt
    rwa [(a.coord q).right_inv hz] at h'
  have eq := coordinate_transition (a.coord q) (a.coord x) (a.orientedCover.smooth q)
    (a.orientedCover.smooth x) (scalarForm C f.val) hd
  rw [ht.fderiv_restrictScalars ℝ] at eq
  let L := fderiv ℂ d z
  refine ⟨_,back_strong (LinearMap.toMatrix' L.toLinearMap) hw,?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  refine (DFunLike.congr_fun eq v).trans ?_
  change atPoint h a C f.val x (fun i ↦ L (v i)) = _
  rw [he]
  exact Frame.realize_pull L v w

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
