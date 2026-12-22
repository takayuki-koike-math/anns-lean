module

public import ANNS.ChapterIII.CompactDivisorFrame
public import ANNS.ChapterIII.LineClosed

/-! # ANNS III.2.146. Flatness in the unit meromorphic frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}


open Atlas Cartier Cartier.Twist PairFrame
variable [T2Space X] [SecondCountableTopology X] (D : Weil.Divisor A.object)
    (g g' : (divisorBundle D).data.Metric)

open Bidegree Pluriharmonic.Punctured

theorem pluri_log_sq {z : H n} (hf : AnalyticAt ℂ f z) (hn : f z ≠ 0) :
    Pluriharmonic.At (fun w ↦ (Real.log (‖f w‖ ^ 2) : ℂ)) z := by
  have h := Pluriharmonic.holomorphic ((branch_analytic hn).comp hf)
  apply (h.re.smul 2).congr
  filter_upwards [hf.continuousAt.eventually (open_domain.eventually_mem hn)] with w hw
  simp [Real.log_pow,branch_real hn hw]

theorem flat_off (d : (divisorBundle D).data.Display)
    (ha : ∀ y ∈ d.base, y ∉ Weil.support D ∧ size D g y = 1) :
    g.lineTheta d = 0 := by
  rw [g.lineTheta_partial]
  apply evaluate_ext
  intro z hz
  rw [map_zero]
  apply (Pluriharmonic.forms_iff (g.φ d) hz).mp
  have hy := d.from_domain hz
  have ht := (ha _ hy).1
  have hf : AnalyticAt ℂ (coordinate D d ∘ d.e.symm) z :=
    d.analytic hz (coord_good D d hy ht)
  apply (pluri_log_sq hf (coord_ne D d hy ht)).congr
  filter_upwards [d.domain.isOpen.eventually_mem hz] with w hw
  have hh := d.from_domain hw
  exact ((g.phi_apply d ⟨w,hw⟩).trans (congrArg Complex.ofReal
    (weight_off D g d hh (ha _ hh).2))).symm

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport