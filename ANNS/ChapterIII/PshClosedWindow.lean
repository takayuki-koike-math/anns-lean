module

public import ANNS.ChapterIII.PshPatch

/-! # ANNS III.2.87. Shrinking a presentation to a closed analytic embedding in an arbitrarily small ambient open neighborhood. -/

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

namespace Patch

variable (a : Patch A x)

def ClosedIn (a : Patch A x) (Ω : Set (H a.dim)) : Prop :=
  a.range ⊆ Ω ∧ IsClosed ((Subtype.val : Ω → H a.dim) ⁻¹' a.range)

theorem neighborhood {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x,P y) :
    ∀ᶠ z in 𝓝 (a.j x),∀ y ∈ a.base,a.j y = z → P y := by
  let y : a.base := ⟨x,a.mem⟩
  have ht : ∀ᶠ w in 𝓝 y, P w.val := (continuous_subtypeVal.tendsto y).eventually hp
  rw [a.pres.embedding.toIsInducing.nhds_eq_comap,eventually_comap] at ht
  exact ht.mono (fun _ h w hw he ↦ h ⟨w,hw⟩ he)

theorem window {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x,P y) {V : Set (H a.dim)}
    (hv : V ∈ 𝓝 (a.j x)) :
    ∃ Ω : Set (H a.dim), IsOpen Ω ∧ a.j x ∈ Ω ∧ Ω ⊆ V ∧
      ∃ (W : Opens X) (i : W ≤ a.base) (hx : x ∈ W), (a.cut i hx).ClosedIn Ω ∧
        ∀ y ∈ W,P y := by
  obtain ⟨Z,hz,he⟩ := isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mp
    (a.locallyClosed.isLocallyClosedAt a.center)
  obtain ⟨Ω,hs,ho,ha⟩ := _root_.mem_nhds_iff.mp ((eventually_mem_set.mpr hv).and
    ((a.neighborhood hp).and he))
  let W : Opens X := ⟨a.base ∩ a.j ⁻¹' Ω,(a.on_base.isOpen_inter_preimage a.base.isOpen ho)⟩
  have i : W ≤ a.base := fun _ hy ↦ hy.1
  have hx : x ∈ W := ⟨a.mem,ha⟩
  refine ⟨Ω,ho,ha,fun _ hy ↦ (hs hy).1,W,i,hx,⟨?_,?_⟩,fun y hy ↦ (hs hy.2).2.1 y hy.1 rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hy.2
  have h : (Subtype.val : Ω → H a.dim) ⁻¹' (a.cut i hx).range =
      (Subtype.val : Ω → H a.dim) ⁻¹' Z := by
    ext z
    change z.val ∈ a.j '' (W : Set X) ↔ z.val ∈ Z
    have e : z.val ∈ a.range ↔ z.val ∈ Z := (hs z.prop).2.2
    rw [← e]
    refine ⟨fun hy ↦ image_mono i hy,?_⟩
    rintro ⟨y,hy,ey⟩
    exact ⟨y,⟨hy,show a.j y ∈ Ω from ey.symm ▸ z.prop⟩,ey⟩
  exact (congrArg IsClosed h).mpr (hz.preimage continuous_subtypeVal)

end Patch

end ANNS.ChapterIII.Plurisubharmonic.Space
