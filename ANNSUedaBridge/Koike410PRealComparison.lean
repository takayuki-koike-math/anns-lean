module

public import ANNSUedaBridge.Koike410PFiniteType

/-! # ANNS V.4.10. Real smoothness on the surface in both coordinate conventions -/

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

theorem plane_real {u : ℂ × ℂ → ℝ} {p : ℂ × ℂ} :
    plane.RealCAt ∞ u p ↔ ContDiffAt ℝ ∞ u p := by
  let e := (plane.chart p).e
  constructor
  · intro h
    have d : ContDiffAt ℝ ∞ (u ∘ e.symm) (e p) := h
    apply (d.comp p ((plane_map p).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
    exact (e.eventually_left_inverse (plane.mem p)).mono fun _ a => congrArg u a.symm
  intro h
  have a := line_iff.mp (Atlas.fst line line p)
  have b := line_iff.mp (Atlas.snd line line p)
  unfold Good InChart at a b
  have v : AnalyticAt ℂ e.symm (e p) := a.prod b
  have hu : ContDiffAt ℝ ∞ u (e.symm (e p)) := by rwa [e.left_inv (plane.mem p)]
  exact hu.comp _ (v.contDiffAt.restrict_scalars ℝ)

variable (c : Covered A) {u : X → ℝ}

theorem real_iff :
    letI := charts c
    A.RealCAt ∞ u x ↔ ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ) ∞ u x := by
  let := charts c
  let e := (c x).choose
  have he : x ∈ e.source := (c x).choose_spec.2
  have a : Admitted A e := (c x).choose_spec.1
  have v := a.backward _ (e.map_source he)
  have k : A.RealCAt ∞ u x ↔ plane.RealCAt ∞ (u ∘ e.symm) (e x) := by
    constructor
    · intro h
      apply smooth_comp _ v
      rwa [e.left_inv he]
    intro h
    apply smooth_congr (smooth_comp h (a.forward _ he))
    exact (e.eventually_left_inverse he).mono fun _ t => congrArg u t.symm
  rw [k,plane_real,_root_.contMDiffAt_iff,modelWithCornersSelf_coe,range_id,
    contDiffWithinAt_univ]
  exact ⟨fun g => ⟨(k.mpr (plane_real.mpr g)).continuousAt,g⟩,And.right⟩

end PlaneModel

end Projective

end
end ANNS.ChapterV.Affine
