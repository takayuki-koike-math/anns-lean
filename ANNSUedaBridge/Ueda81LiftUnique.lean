module

public import ANNSUedaBridge.Ueda81LiftClass

/-! # ANNS IV.8.1. The difference on an arbitrary cover determines the cocycle uniquely. -/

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

omit [T2Space X] in
include e in
theorem unique {c d : Cycle (Graded.homSheaf C n) U} (hc : Difference L c)
    (hd : Difference L d) : c = d := by
  have he : c.val = d.val := by
    funext i j p hi hj
    obtain ⟨k,hk,_⟩ := e.hits i p hi
    let V := U i ⊓ U j ⊓ B.W k
    let q : V := ⟨p,⟨hi,hj⟩,hk⟩
    let a : D.extension.group V := D.localFrame (ι k) (fun _ hx => e.sub k hx.2)
    let li : V ≤ U i := inf_le_left.trans inf_le_left
    let lj : V ≤ U j := inf_le_left.trans inf_le_right
    have eq := (hc i j V li lj a q).trans (hd i j V li lj a q).symm
    have hv : D.conormal a q = Graded.basis B p k hk :=
      e.frame_conormal k inf_le_right q
    rw [hv] at eq
    have v : c.val i j p hi hj (Graded.basis B p k hk) =
        d.val i j p hi hj (Graded.basis B p k hk) := Subtype.ext eq
    apply LinearMap.ext
    intro w
    obtain ⟨z,rfl⟩ := Graded.basis_span B p k hk w
    rw [map_smul,map_smul,v]
  cases c
  cases d
  cases he
  rfl

include e in
theorem unique_class (hs : Smooth C) (hc : IsCompact C) (hu : iSup U = ⊤)
    {c : Cycle (Graded.homSheaf C n) U} (hd : Difference L c) :
    c.cohomology = F.ueda hs hc := by
  rw [e.unique hd (e.onCover_formula (empty hs hc) hu)]
  exact e.class_formula hu hs hc

end Realizes

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
