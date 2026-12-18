module

public import ANNS.ChapterIII.PshSameFunctions

/-! # ANNS III.2.92. Global Stein presentations as local patches for the extension criterion. -/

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

variable {j : X → H n}

/-- Restriction to the top open, with the same sections. -/
theorem top_chart (A : Functions X) :
    Chart (onOpen A ⊤) A (fun p : (⊤ : Opens X) ↦ p.val) := by
  refine ⟨(⊤ : Opens X).isOpen.isOpenEmbedding_subtypeVal,?_,?_⟩
  · intro V W hv t
    let i : Open.up ⊤ V ≤ W := by rintro _ ⟨x,hx,rfl⟩; exact hv hx
    exact ⟨ρ A.R i t,fun x _ ↦ A.res i ⟨x.val.val,(Open.up_mem ⊤ x.val).mpr x.property⟩ t⟩
  · intro W t
    exact ⟨Open.up ⊤ W,t,rfl,fun _ _ ↦ rfl⟩

def globalPatch (hj : Presentation A j) (x : X) : Patch A x where
  base := ⊤
  mem := trivial
  dim := n
  j := j
  pres := (top_chart A).presentation hj

theorem of_global {P : Condition D} (hj : Presentation A j)
    {g : H n → D} (hg : P n univ g) (he : ∀ x, u x = g (j x)) :
    HasOn A P u univ :=
  fun x _ ↦ ⟨globalPatch hj x,univ,g,isOpen_univ,mem_univ _,hg,Eventually.of_forall he⟩

end ANNS.ChapterIII.Plurisubharmonic.Space
