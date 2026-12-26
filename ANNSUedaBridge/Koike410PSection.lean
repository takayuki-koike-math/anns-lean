module

public import ANNSUedaBridge.Koike410PGluing

/-! # ANNS V.4.10. Holomorphic projection and the embedded section at infinity -/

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

variable [T2Space X] [T2Space Y]

theorem chart_base {z : Total D} (h : z ∈ (chart D i).source) :
    (chart D i z).1 = base D z := by
  have a := (target_iff _).mp ((chart D i).map_source h)
  have b := base_param a (chart D i z).2
  change base D (param D i (chart D i z)) = _ at b
  rwa [param_chart h,eq_comm] at b

theorem chart_zero {z : Total D} (h : z ∈ (chart D i).source) :
    z ∈ range (infinity D) ↔ (chart D i z).2 = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [chart_infinity ((infinity_source _).mp h)]
  · intro a
    refine ⟨(chart D i z).1,?_⟩
    rw [← param_zero D i,← a]
    exact param_chart h

variable [Nonempty Y]

theorem regular_infinity (D : Presentation B J L) : A.Regular (atlas D) (infinity D) := by
  intro x
  obtain ⟨i,hx⟩ := D.covers x
  let f := fun u : X => (u,(0:ℂ))
  have g : A.RegularAt (A.prod line) f x :=
    (A.identity _).pair (line_iff.mpr (show A.Good (fun _ => 0) x from analyticAt_const))
  apply ((regular_param (p := (x,0)) hx).comp (F := f) g).congr
  exact Eventually.of_forall (fun z => param_zero D i z)

theorem regular_base (D : Presentation B J L) : (atlas D).Regular A (base D) := by
  intro z
  rcases dichotomy D z with h | e
  · have g := regular_finite (D := D) (z := z) h
    apply ((D.reg _).comp g).congr
    change z ∈ range (embed D) at h
    rw [← finite_source] at h
    filter_upwards [(finite D).open_source.mem_nhds h] with t ht
    exact congrArg (base D) (embed_finite ht)
  obtain ⟨i,h⟩ := D.covers (base D z)
  have f : z ∈ (chart D i).source := by
    have a := (infinity_source (D := D) (i := i) _).mpr h
    rwa [e] at a
  apply ((Atlas.fst A line _).comp (regular_chart f)).congr
  filter_upwards [(chart D i).open_source.mem_nhds f] with t ht using chart_base ht

theorem regular_equation {z : Total D} (h : z ∈ (chart D i).source) :
    (atlas D).Good (fun t => (chart D i t).2) z :=
  line_iff.mp ((Atlas.snd A line _).comp (regular_chart h))

omit [Nonempty Y] [T2Space X] [T2Space Y] in
theorem has_finite (D : Presentation B J L) [Nonempty X] : Nonempty Y := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,_⟩ := D.covers x
  exact ⟨D.put i (x,0)⟩

omit [Nonempty Y] in
theorem separated (D : Presentation B J L) : T2Space (Total D) := by
  let := Atlas.locallyCompact (A := B)
  infer_instance

end Projective

end
end ANNS.ChapterV.Affine
