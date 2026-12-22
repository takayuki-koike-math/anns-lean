module

public import ANNS.ChapterIII.PshStablePull
public import ANNS.ChapterIII.StrictCorrection

/-! # ANNS III.2.87. Independence of the ambient embedding in the strict and simultaneous Cᵏ strict cases. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Space

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent TopologicalSpace CategoryTheory
open Oka.Stein Oka.Grauert Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z} {x : X} {y : Y}
    {n m k : ℕ} {D : Type} {u : X → D} {U V : Opens X} {f : TopCat.of X ⟶ TopCat.of Y}

open Strict

theorem Patch.two_lifts (a b : Patch A x) :
    ∃ (F : H a.dim → H b.dim) (G : H b.dim → H a.dim),AnalyticAt ℂ F (a.j x) ∧
      AnalyticAt ℂ G (F (a.j x)) ∧ b.j =ᶠ[𝓝 x] F ∘ a.j ∧
      ∀ᶠ y in 𝓝 x,square (defect F G (a.j y)) = 0 := by
  obtain ⟨F,hf,he⟩ := a.change b
  obtain ⟨G,hg,hd⟩ := b.change a
  have he' : b.j x = F (a.j x) := he.eq_of_nhds
  rw [he'] at hg
  exact ⟨F,G,hf,hg,he,defect_zero (hd.trans (he.fun_comp G))⟩

theorem strict_any (a : Patch A x) {v : X → WithBot ℝ} :
    StrictPshAt A v x ↔ InPatch a strict v := by
  refine ⟨?_,fun h ↦ ⟨a,h⟩⟩
  rintro ⟨b,S,w,_,hx,hw,he⟩
  obtain ⟨F,G,hf,hg,hb,hz⟩ := a.two_lifts b
  have ht : F (a.j x) ∈ S := (show b.j x = F (a.j x) from hb.eq_of_nhds) ▸ hx
  have h := (StrictAt.correct (hw _ ht) hf hg).near
  obtain ⟨D,hd,ho,ha⟩ := _root_.mem_nhds_iff.mp h
  refine ⟨D,shift (w ∘ F) (square ∘ defect F G),ho,ha,fun _ hy ↦ hd hy,?_⟩
  filter_upwards [he,hb,hz] with y hy hy' hy''
  simp only [Function.comp_apply] at hy hy' ⊢
  simp [hy,hy',shift_apply,hy'']

theorem strict_joint_any (a : Patch A x) {l : ℕ∞ω} {v : X → ℝ} :
    CkStrictAt A l v x ↔ InPatch a (joint l strict) v := by
  refine ⟨?_,fun h ↦ ⟨a,h⟩⟩
  rintro ⟨b,S,w,ho,hx,⟨hc,hw⟩,he⟩
  obtain ⟨F,G,hf,hg,hb,hz⟩ := a.two_lifts b
  have ht : F (a.j x) ∈ S := (show b.j x = F (a.j x) from hb.eq_of_nhds) ▸ hx
  let z := square ∘ defect F G
  have hh : StrictAt (shift (Plane.ofReal (w ∘ F)) z) (a.j x) :=
    StrictAt.correct (hw _ ht) hf hg
  rw [shift_real] at hh
  have hD := defect_analytic hf hg
  obtain ⟨D,hd,hd',ha⟩ := _root_.mem_nhds_iff.mp
    (hh.near.and (hf.eventually_analyticAt.and
      (hD.eventually_analyticAt.and (hf.continuousAt.eventually (ho.eventually_mem ht)))))
  refine ⟨D,(w ∘ F) + z,hd',ha,⟨?_,fun _ hy ↦ (hd hy).1⟩,?_⟩
  · have h₁ : ContDiffOn ℝ l (w ∘ F) D := stable_smooth l hd' ho
      (fun _ hy ↦ (hd hy).2.1) (fun _ hy ↦ (hd hy).2.2.2) hc
    have h₂ : ContDiffOn ℝ l z D := fun y hy ↦ ((square_smooth _ l).contDiffAt.comp y
      ((hd hy).2.2.1.contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
    exact h₁.add h₂
  filter_upwards [he,hb,hz] with y hy hy' hy''
  simp only [Function.comp_apply] at hy hy' ⊢
  simp [hy,hy',z,hy'']

end ANNS.ChapterIII.Plurisubharmonic.Space
