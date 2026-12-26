module

public import ANNSUedaBridge.Ueda81LiftDifference

/-! # ANNS IV.8.1. Agreement of the refined cocycle over repeated indices. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace FlatData
open CategoryTheory.Limits Opposite
variable {D : FlatData C J} {F : D.DefiningMap n}
    {V W T : Opens C} {U : I → Opens C}


namespace Realizes

variable [T2Space X] {π : K → I} {L : ∀ i,LiftOn F (U i)} (e : Realizes L B ι π)

variable (h : interior C = ∅)

theorem same_index (i j : K) (p : C) (hi : p ∈ B.W i) (hj : p ∈ B.W j) (he : π i = π j) :
    (homCycle h e.toRepresents.order).val i j p hi hj = 0 := by
  let V := B.W i ⊓ B.W j
  let q : V := ⟨p,hi,hj⟩
  let a : D.extension.group V := D.localFrame (ι i) (fun _ hx => e.sub _ hx.1)
  have eq := e.on_section h i j inf_le_left inf_le_right a q
  have z : ((L (π j)).app (inf_le_right.trans (e.le j)) a).val q =
      ((L (π i)).app (inf_le_left.trans (e.le i)) a).val q := by
    have key (u v : I) (hu : V ≤ U u) (hv : V ≤ U v) (h : u = v) :
        (L u).app hu a = (L v).app hv a := by
      subst v
      rfl
    rw [key _ _ _ (inf_le_left.trans (e.le i)) he.symm]
  have con : D.conormal a q = Graded.basis B p i hi :=
    e.frame_conormal i inf_le_left q
  rw [z,sub_self,con] at eq
  have zero : (homCycle h e.toRepresents.order).val i j p hi hj
      (Graded.basis B p i hi) = 0 := Subtype.ext eq
  apply LinearMap.ext
  intro x
  obtain ⟨b,rfl⟩ := Graded.basis_span B p i hi x
  rw [map_smul,zero,smul_zero]
  rfl

theorem change_indices (i j k l : K) (p : C) (hi : p ∈ B.W i) (hj : p ∈ B.W j)
    (hk : p ∈ B.W k) (hl : p ∈ B.W l) (a : π i = π k) (b : π j = π l) :
    (homCycle h e.toRepresents.order).val i j p hi hj =
      (homCycle h e.toRepresents.order).val k l p hk hl := by
  let c := homCycle h e.toRepresents.order
  have u := c.add i k l p hi hk hl
  have v := c.add i j l p hi hj hl
  have hk0 : c.val i k p hi hk = 0 := e.same_index h _ _ p hi hk a
  have hl0 : c.val j l p hj hl = 0 := e.same_index h _ _ p hj hl b
  rw [hk0,zero_add] at u
  rw [hl0,add_zero] at v
  exact v.trans u.symm

end Realizes

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
