module

public import ANNS.ChapterIII.IntersectionExactCut
public import ANNS.ChapterIII.IntegrationUnique

/-! # ANNS III.2.142. Vanishing of the compact cycle integral on arbitrary exact forms -/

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

include hc in
theorem compact_trace (g : Form h a C k) :
    IsCompact (supp h a C g ∩ Z) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  exact hc.inter_left isClosed_closure

def trace (g : Form h a C 2) : ℂ := s.along h a b C g (compact_trace h a C hc g)

include ha in
theorem trace_cut (g : Form h a C 2) (χ : Cutoff h a Z) :
    trace h a C s b hc g = s.current h a b C K (Cut h a C K χ g) :=
  s.along_eq_current h a b C K g _ ha _ (fun _ hx => (cut_near h a C K χ g hx).self_of_nhds.symm)

include ha K in
theorem trace_unique (s' : Source R Z) (b' : s'.smooth.chart.atlas.Pure 1) (g : Form h a C 2) :
    trace h a C s b hc g = trace h a C s' b' hc g := by
  obtain ⟨χ⟩ := exists_cutoff h a hc
  rw [trace_cut h a C K s b ha hc g χ,trace_cut h a C K s' b' ha hc g χ,
    s.current_unique h a b C K s' b']

include ha K in
theorem trace_exact (u : Form h a C 1) :
    trace h a C s b hc (derivative h a C u) = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  obtain ⟨χ⟩ := exists_cutoff h a hc
  let v := Cut h a C K χ u
  have he : ∀ x ∈ Z,field h a C (derivative h a C u) x =
      field h a C (testDCLM C K v).val x := by
    intro x hx
    exact (derivative_congr h a C (cut_near h a C K χ u hx)).symm
  rw [trace,s.along_eq_current h a b C K _ _ ha _ he]
  have hclosed : ∀ j,currentD (p := 1) C K j (s.current h a b C K) = 0 :=
    s.current_closed h a b C K
  have ht := DFunLike.congr_fun (hclosed 1) v
  rw [currentD_apply] at ht
  simp at ht
  exact ht

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection