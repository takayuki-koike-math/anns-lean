module

public import ANNS.ChapterIII.IntersectionTrace

/-! # ANNS III.2.142. The trace is insensitive to changing a representative by an exact form -/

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

variable (s : Source R Z) (b : s.smooth.chart.atlas.Pure 1) (ha : AnalyticSubset R Z)
    (hc : IsCompact Z)

theorem field_test_add (g f : Test h a C K k) (x : R.space) :
    letI := h.hausdorff
    letI := a.charted
    letI := a.real ∞
    field h a C (g+f).val x = field h a C g.val x + field h a C f.val x := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  change scalarForm C (g.val + f.val) x = scalarForm C g.val x + scalarForm C f.val x
  unfold scalarForm
  rw [← SmoothBundle.CoordinateCover.globalEvaluation_apply,map_add,map_add]
  rfl

include ha K in
theorem trace_add {g f v : Form h a C 2}
    (e : ∀ x ∈ Z,field h a C v x = field h a C g x + field h a C f x) :
    trace h a C s b hc v = trace h a C s b hc g + trace h a C s b hc f := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  obtain ⟨χ⟩ := exists_cutoff h a hc
  rw [trace_cut h a C K s b ha hc g χ,trace_cut h a C K s b ha hc f χ,← map_add]
  refine s.along_eq_current h a b C K v _ ha _ ?_
  intro x hx
  rw [field_test_add,(cut_near h a C K χ g hx).self_of_nhds,
    (cut_near h a C K χ f hx).self_of_nhds,e x hx]

include ha K in
theorem trace_change {g f : Form h a C 2} (u : Form h a C 1)
    (e : ∀ x ∈ Z,field h a C f x = field h a C g x + field h a C (derivative h a C u) x) :
    trace h a C s b hc f = trace h a C s b hc g := by
  rw [trace_add h a C K s b ha hc e,trace_exact h a C K s b ha hc u,add_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection