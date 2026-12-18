module

public import ANNS.ChapterIII.PshPatchLifts

/-! # ANNS III.2.87. Changing embeddings and pulling back local extensions through holomorphic maps, without the disk criterion. -/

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

structure HasLifts (A : Functions X) (B : Functions Y) (φ : X → Y) (x : X) : Prop where
  cont : ContinuousAt φ x
  lift : ∀ (a : Patch A x) (b : Patch B (φ x)),
    ∃ F : H a.dim → H b.dim,AnalyticAt ℂ F (a.j x) ∧ b.j ∘ φ =ᶠ[𝓝 x] F ∘ a.j

def Stable (P : Condition D) : Prop :=
  ∀ {n m : ℕ} {S : Set (H m)} {T : Set (H n)} {F : H m → H n} {g : H n → D},
    IsOpen S → IsOpen T → AnalyticOnNhd ℂ F S → MapsTo F S T → P n T g → P m S (g ∘ F)

theorem stable_ps : Stable ps :=
  fun hs ht ha hm h ↦ proposition_2_83 h ht hs ha hm

theorem stable_smooth (l : ℕ∞ω) : Stable (smooth l) := by
  intro n m S T F g _ _ ha hm h
  exact ContDiffOn.comp h (fun y hy ↦ ((ha y hy).contDiffAt.restrict_scalars ℝ).contDiffWithinAt) hm

theorem stable_joint (l : ℕ∞ω) {p : Condition (WithBot ℝ)} (h : Stable p) :
    Stable (joint l p) :=
  fun hs ht ha hm hv ↦ ⟨stable_smooth l hs ht ha hm hv.1,h hs ht ha hm hv.2⟩

theorem hasLifts (hf : Oka.Grauert.Map A B f) (x : X) : HasLifts A B f x :=
  ⟨f.hom.continuous.continuousAt,fun a ↦ a.lift_map hf⟩

theorem self_lifts (A : Functions X) (x : X) : HasLifts A A id x :=
  ⟨continuousAt_id,fun a b ↦ a.change b⟩

variable {P : Condition D} {φ : X → Y} {v : Y → D}

theorem InPatch.pull {b : Patch B (φ x)} (h : InPatch b P v) (hP : Stable P)
    (hf : HasLifts A B φ x) (a : Patch A x) : InPatch a P (v ∘ φ) := by
  obtain ⟨T,g,ho,hx,hg,he⟩ := h
  obtain ⟨F,hF,hm⟩ := hf.lift a b
  have hy : F (a.j x) ∈ T := (show b.j (φ x) = F (a.j x) from hm.eq_of_nhds) ▸ hx
  obtain ⟨S,hs,hS,hx'⟩ := _root_.mem_nhds_iff.mp
    (hF.eventually_analyticAt.and (hF.continuousAt.eventually (ho.eventually_mem hy)))
  refine ⟨S,g ∘ F,hS,hx',hP hS ho (fun _ hz ↦ (hs hz).1) (fun _ hz ↦ (hs hz).2) hg,?_⟩
  exact (he.comp_tendsto hf.cont).trans (hm.fun_comp g)

theorem Extends.pull (h : Extends B P v (φ x)) (hP : Stable P)
    (hf : HasLifts A B φ x) (a : Patch A x) : Extends A P (v ∘ φ) x := by
  obtain ⟨_,h⟩ := h
  exact ⟨a,h.pull hP hf a⟩

theorem in_any (hP : Stable P) (a : Patch A x) : Extends A P u x ↔ InPatch a P u := by
  constructor
  · rintro ⟨b,h⟩
    exact InPatch.pull (φ := id) (b := b) h hP (self_lifts A x) a
  exact fun h ↦ ⟨a,h⟩

end ANNS.ChapterIII.Plurisubharmonic.Space
