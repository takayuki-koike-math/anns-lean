module

public import ANNS.ChapterIII.PshSpaceLocal

/-! # ANNS III.2.87. A pullback between the actual sheaves gives a holomorphic ambient lift in every pair of presentations. -/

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

theorem represent {v : X → ℂ} (h : V ≤ a.base) (hx : x ∈ V)
    (s : (onOpen A V).Global) (hs : ∀ y : V, (onOpen A V).val s y = v y) :
    ∃ g : H a.dim → ℂ, AnalyticAt ℂ g (a.j x) ∧ v =ᶠ[𝓝 x] g ∘ a.j := by
  obtain ⟨g,hg,he⟩ := (a.cut h hx).pres.localRep ⟨x,hx⟩ ⊤ trivial s
  refine ⟨g,hg,?_⟩
  have ht : ∀ᶠ y : V in 𝓝 (⟨x,hx⟩ : V),v y.val = g (a.j y.val) :=
    he.mono fun y hy ↦ (hs y).symm.trans (hy trivial)
  have hm := V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨x,hx⟩ : V)
  change Filter.map Subtype.val (𝓝 (⟨x,hx⟩ : V)) = 𝓝 x at hm
  rw [← hm]
  exact ht

theorem lift_map (hf : Oka.Grauert.Map A B f) (b : Patch B (f x)) :
    ∃ F : H a.dim → H b.dim,AnalyticAt ℂ F (a.j x) ∧ (b.j ∘ f) =ᶠ[𝓝 x] F ∘ a.j := by
  let W := a.base ⊓ pre f b.base
  have hx : x ∈ W := ⟨a.mem,b.mem⟩
  have h (i : Fin b.dim) : ∃ g : H a.dim → ℂ, AnalyticAt ℂ g (a.j x) ∧
      ∀ᶠ y in 𝓝 x,b.j (f y) i = g (a.j y) := by
    obtain ⟨t,ht⟩ := b.pres.pull ⊤ (fun w ↦ w i)
      (fun _ _ ↦ (ContinuousLinearMap.proj i : H b.dim →L[ℂ] ℂ).analyticAt _)
    obtain ⟨s,hs⟩ := hf.pull_global (W := W) (D := b.base) inf_le_right t
    exact a.represent (v := fun z ↦ b.j (f z) i) inf_le_left hx s
      (fun y ↦ (hs y).trans (ht ⟨⟨f y,y.property.2⟩,trivial⟩))
  choose g hg he using h
  exact ⟨fun z i ↦ g i z,AnalyticAt.pi hg,(eventually_all.mpr he).mono fun _ hy ↦ funext hy⟩

theorem change (b : Patch A x) :
    ∃ F : H a.dim → H b.dim,AnalyticAt ℂ F (a.j x) ∧ b.j =ᶠ[𝓝 x] F ∘ a.j :=
  a.lift_map (Oka.Grauert.Map.id A) b

end Patch

end ANNS.ChapterIII.Plurisubharmonic.Space
