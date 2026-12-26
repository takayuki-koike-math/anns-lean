module

public import ANNSUedaBridge.Koike410PGenerator
public import ANNSUedaBridge.Koike410PEquivalence

/-! # ANNS V.4.10. The same ambient surface for the original and normalized equations -/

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

open Ueda Ueda.Geometry ANNS.ChapterIV.SmoothCurve
namespace Ruled

local notation "E₂" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)
variable [T2Space X] [T2Space Y] [Nonempty Y]
    (b : A.Pure 1) (D : Presentation B J L)

omit [T2Space X] in
theorem charts_eq {A' : Atlas X} (c : PlaneModel.Covered A) (d : PlaneModel.Covered A')
    (h : A.Regular A' id) (k : A'.Regular A id) :
    PlaneModel.charts c = PlaneModel.charts d := by
  let build (P : OpenPartialHomeomorph X E₂ → Prop)
      (a : ∀ x, ∃ e, P e ∧ x ∈ e.source) : ChartedSpace E₂ X := {
    atlas := {e | P e}
    chartAt := fun x => (a x).choose
    mem_chart_source := fun x => (a x).choose_spec.2
    chart_mem_atlas := fun x => (a x).choose_spec.1 }
  have eq : PlaneModel.Admitted A = PlaneModel.Admitted A' := by
    ext e
    exact ⟨fun u => ⟨fun x hx => (u.forward x hx).comp (k x),
      fun y hy => (h _).comp (u.backward y hy)⟩,
      fun u => ⟨fun x hx => (u.forward x hx).comp (h x),
      fun y hy => (k _).comp (u.backward y hy)⟩⟩
  have e : ∀ (P Q : OpenPartialHomeomorph X E₂ → Prop)
      (a : ∀ x, ∃ e, P e ∧ x ∈ e.source) (d : ∀ x, ∃ e, Q e ∧ x ∈ e.source),
      P = Q → build P a = build Q d := by
    rintro P _ a d rfl
    rfl
  exact e _ _ c d eq

variable {D} (t : D.Reduction)

theorem same_surface :
    surface b D = surface b (normalized t) :=
  charts_eq (PlaneModel.cover b D) (PlaneModel.cover b (normalized t))
    (regular_normalized t) (regular_original t)

end Ruled

end Projective

end
end ANNS.ChapterV.Affine
