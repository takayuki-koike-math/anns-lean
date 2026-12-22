module

public import ANNS.ChapterIII.DivisorSectionNorm
public import ANNS.ChapterIII.GlobalSingularCurvature

/-! # ANNS III.2.139–140. The singular metric attached to a section and its canonical plurisubharmonic weights -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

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

open Atlas Atlas.Potential Plurisubharmonic.PotentialCurrent
variable (hs : nondegenerate s)


include hs in
theorem log_integrable :
    LocallyIntegrableOn (logNorm s h ∘ a.e.symm) a.domain volume :=
  ((regular_equation s a hs).log_L1.sub
    ((h.smooth_weight a).continuousOn.locallyIntegrableOn a.domain.isOpen.measurableSet)).congr
      (log_ae s h a hs).symm

def attached : L.data.SingularMetric where
  reference := h
  correction := logNorm s h
  integrable a := log_integrable s h a hs

theorem weight_off (hx : x ∈ a.base) (hn : ev L x s ≠ 0) :
    (attached s h hs).weight a x = Real.log (‖coeff s a x‖ ^ 2) := by
  change logNorm s h x + h.weight a x = _
  rw [log_formula s h a hx (mt (coeff_zero s a hx).mp hn),sub_add_cancel]

theorem weight_ae :
    (attached s h hs).weight a ∘ a.e.symm =ᵐ[volume.restrict (a.domain : Set _)]
      realLog (equation s a) := by
  filter_upwards [log_ae s h a hs] with z hz
  exact (congrArg (· + h.weight a (a.e.symm z)) hz).trans (sub_add_cancel _ _)

theorem weight_psh : (attached s h hs).RepresentsWeight a (Poles.single ∘ coeff s a) := by
  have hr := (regular_equation s a hs).represents
  refine ⟨⟨?_,?_⟩,hr.ae.trans ?_⟩
  · exact fun y hy => (psh_iff a.admitted (a.source hy)).mpr
      ⟨_,a.domain.isOpen,a.to_domain hy,hr.psh⟩
  · intro y hy
    exact (closure_coords (a.source hy)).mp ((regular_equation s a hs).dense (a.to_domain hy))
  · filter_upwards [weight_ae s h a hs] with z hz
    exact congrArg (fun r : ℝ => (r : WithBot ℝ)) hz.symm

theorem semipositive : (attached s h hs).Semipositive :=
  (attached s h hs).semipositive_iff.mpr fun a => ⟨_,weight_psh s h a hs⟩

theorem psh_value (hx : x ∈ a.base) :
    (attached s h hs).pshWeight a (semipositive s h hs) x = Poles.single (coeff s a x) :=
  ((attached s h hs).represents_weight a _).unique _ _ (weight_psh s h a hs) hx

theorem independent (k : L.data.Metric) :
    (attached s h hs).Equivalent (attached s k hs) :=
  fun a => (weight_ae s h a hs).trans (weight_ae s k a hs).symm

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
