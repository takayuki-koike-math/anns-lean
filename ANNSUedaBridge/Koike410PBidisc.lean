module

public import ANNSUedaBridge.Koike410PSmoothTheorem

/-! # ANNS V.4.10. A two-dimensional model for transferring the affine completion to surface charts -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

namespace PlaneModel

abbrev plane : Atlas (ℂ × ℂ) := line.prod line

theorem line_map (z : ℂ) : AnalyticAt ℂ lineHomeo z :=
  (analyticAt_pi_iff (f := fun _ : Fin 1 => (id : ℂ → ℂ))).mpr fun _ => analyticAt_id

theorem plane_map (p : ℂ × ℂ) : AnalyticAt ℂ (plane.chart p).e p := by
  have a := (line_map p.1).comp (ContinuousLinearMap.fst ℂ ℂ ℂ |>.analyticAt p)
  have b := (line_map p.2).comp (ContinuousLinearMap.snd ℂ ℂ ℂ |>.analyticAt p)
  exact ((Chart.flatten 1 1).analyticAt _).comp (a.prod b)

theorem analytic {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (h : plane.Good f p) :
    AnalyticAt ℂ f p := by
  unfold Good InChart at h
  apply (h.comp (plane_map p)).congr
  exact ((plane.chart p).e.eventually_left_inverse (plane.mem p)).mono fun _ e => congrArg f e

theorem good {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (h : AnalyticAt ℂ f p) :
    plane.Good f p := by
  have a := line_iff.mp (Atlas.fst line line p)
  have b := line_iff.mp (Atlas.snd line line p)
  unfold Good InChart at a b
  have u : AnalyticAt ℂ (plane.chart p).e.symm ((plane.chart p).e p) := a.prod b
  have e : AnalyticAt ℂ f ((plane.chart p).e.symm ((plane.chart p).e p)) := by
    rwa [(plane.chart p).e.left_inv (plane.mem p)]
  exact e.comp u

theorem analytic_pair {f : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ}
    (h : plane.RegularAt plane f p) : AnalyticAt ℂ f p := by
  obtain ⟨a,b⟩ := prod_iff.mp h
  exact (analytic (line_iff.mp a)).prod (analytic (line_iff.mp b))

structure Admitted (A : Atlas X) (e : OpenPartialHomeomorph X (ℂ × ℂ)) : Prop where
  forward : ∀ x ∈ e.source, A.RegularAt plane e x
  backward : ∀ p ∈ e.target, plane.RegularAt A e.symm p

def Covered (A : Atlas X) : Prop :=
  ∀ x : X, ∃ e, Admitted A e ∧ x ∈ e.source

variable (c : Covered A)

@[instance_reducible] def charts (c : Covered A) : ChartedSpace (ℂ × ℂ) X where
  atlas := {e | Admitted A e}
  chartAt x := (c x).choose
  mem_chart_source x := (c x).choose_spec.2
  chart_mem_atlas x := (c x).choose_spec.1

theorem manifold :
    letI := charts c
    IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X := by
  let := charts c
  apply isManifold_of_contDiffOn
  intro e d he hd z hz
  have a : Admitted A e := he
  have b : Admitted A d := hd
  have r := (b.forward _ hz.1.2).comp (a.backward _ hz.1.1)
  exact (analytic_pair r).contDiffAt.contDiffWithinAt

end PlaneModel

end Projective

end
end ANNS.ChapterV.Affine
