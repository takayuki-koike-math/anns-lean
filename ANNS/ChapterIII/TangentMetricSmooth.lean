module

public import ANNS.ChapterIII.TangentMetricFrame
public import ANNS.ChapterIII.SmoothFieldSections

/-! # ANNS v1.2 p.517, III.2.178. Smoothness of the metric dual as a section of the tangent bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

open Set Filter ANNS.ChapterIII
open scoped Topology Classical ENat
namespace ANNS.ChapterIII.ComplexGeometry.CurveMetricDual

open ComplexTangent TopologicalSpace Atlas HolBundle HolBundle.Presentation KodairaEmbedding
open CurveLocalOrder
open scoped ContDiff ComplexConjugate ComplexOrder
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    (η : Global (Tangent.cotangent b)) (g : (Tangent.bundle b).data.Metric)
    {i x : X}



variable (a : (Tangent.bundle b).data.Display)

open Bidegree
theorem smooth_rep :
    ContDiffOn ℝ ∞ (fun z ↦ a.frame.read (a.e.symm z) (W b η g (a.e.symm z)) 0) a.domain := by
  intro z hz
  have ha := a.analytic hz (differentialIn_good b η a (a.from_domain hz))
  have hf : ContDiffAt ℝ ∞ (differentialIn b η a ∘ a.e.symm) z :=
    ha.contDiffAt.restrict_scalars ℝ
  have hg : ContDiffAt ℝ ∞ (normIn b g a ∘ a.e.symm) z :=
    (g.smooth a 0 0).contDiffAt (a.domain.isOpen.mem_nhds hz)
  have hi : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) ((normIn b g a ∘ a.e.symm) z) :=
    analyticAt_id.inv (normIn_ne b g a (a.from_domain hz))
  have hu := hf.mul ((hi.contDiffAt (n:=∞)).restrict_scalars ℝ |>.comp z hg)
  apply ContDiffAt.contDiffWithinAt
  apply (Complex.conjCLE.contDiff.contDiffAt.comp z hu).congr_of_eventuallyEq
  filter_upwards [a.domain.isOpen.eventually_mem hz] with y hy
  refine (display_value b η g a (a.from_domain hy)).trans ?_
  exact congrArg conj (div_eq_mul_inv _ _)

theorem W_smooth :
    (Tangent.bundle b).data.IsSmoothSection ⊤ (fun y ↦ W b η g y.val) := by
  intro u
  let f : H u.val.dim → ℂ :=
    fun z ↦ u.val.frame.read (u.val.e.symm z) (W b η g (u.val.e.symm z)) 0
  refine ⟨fun _ ↦ Bidegree.ofSmooth f (smooth_rep b η g u.val),?_⟩
  intro x hx j
  rw [Subsingleton.elim j 0]
  refine (ofSmooth_eq f (smooth_rep b η g u.val) (u.val.to_domain hx)).eq_of_nhds.trans ?_
  unfold f
  rw [u.val.e.left_inv (u.val.source hx)]

def field : (Tangent.bundle b).data.SmoothSection ⊤ := ⟨_,W_smooth b η g⟩

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
