module

public import ANNS.ChapterIII.TraceComparison
public import ANNS.ChapterIII.IntegrationClosed

/-! # ANNS III.2.142. A cutoff equal to one near the cycle preserves the exterior derivative there -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration
variable {T S : LocRingSpC} {Z : Set R.space}

open Bundle ManifoldSimplexCurrents ManifoldExteriorDerivative
open scoped Manifold ContDiff
open Integration.Source
variable {n k : ℕ} (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

def derivative (u : Form h a C k) : Form h a C (k+1) := by
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  exact smoothD C u

def Cut (χ : Cutoff h a Z) (u : Form h a C k) : Test h a C K k :=
  cut h a C K u ⟨χ.weight,χ.smooth,χ.compact,fun x hx => χ.one_near x hx.2⟩

theorem cut_near (χ : Cutoff h a Z) (u : Form h a C k) {x : R.space} (hx : x ∈ Z) :
    ∀ᶠ y in 𝓝 x,field h a C (Cut h a C K χ u).val y = field h a C u y := by
  filter_upwards [χ.one_near x hx] with y hy
  change χ.weight y = 1 at hy
  rw [Cut,field_cut]
  exact (congrArg (fun c : ℂ => c • field h a C u y) hy).trans (one_smul _ _)

theorem derivative_congr {u v : Form h a C k} {x : R.space}
    (he : ∀ᶠ y in 𝓝 x,field h a C u y = field h a C v y) :
    field h a C (derivative h a C u) x = field h a C (derivative h a C v) x := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  obtain ⟨j,hj⟩ := C.modelCover.covers x
  have h' : ∀ᶠ y in 𝓝 ((C.chart j).symm (C.chart j x)),
      scalarForm C u y = scalarForm C v y := by
    rw [(C.chart j).left_inv hj]
    exact he
  have heq : coordinate (C.chart j) (scalarForm C u) =ᶠ[𝓝 (C.chart j x)]
      coordinate (C.chart j) (scalarForm C v) := by
    filter_upwards [((C.chart j).continuousAt_symm ((C.chart j).map_source hj)).eventually h']
      with y hy
    unfold coordinate
    rw [hy]
  change scalarForm C (smoothD C u) x = scalarForm C (smoothD C v) x
  rw [smoothD_scalarForm,smoothD_scalarForm,d_eq_inChart C _ (coordinate_smooth C u) j hj,
    d_eq_inChart C _ (coordinate_smooth C v) j hj]
  unfold inChart
  rw [heq.extDeriv_eq]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection