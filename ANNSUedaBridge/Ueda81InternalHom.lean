module

public import ANNSUedaBridge.Ueda81Actions

/-! # ANNS IV.8.1. The coefficient sheaf of linear maps out of I / I². -/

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

namespace Graded

open CategoryTheory.Limits Opposite
variable {U V : Opens C}

/-- A field of linear maps between the two graded pieces is a section
of the Hom sheaf precisely when it sends local sections to local sections
on every subopen. -/
def Regular (F : (p : V) → Maps p.val n) : Prop :=
  ∀ (U : Opens C) (h : U ≤ V) (s : (degree C 0).group U),
    (degree C (n+1)).pred (U := U) (fun p => (F ⟨p.val,h p.property⟩
      ⟨s.val p,s.property.2 p⟩).val)

instance mapsGroup (p : C) (n : ℕ) : AddCommGroup (Maps p n) :=
  LinearMap.addCommGroup

/-- Hom of the conormal sheaf into the (n+2)-nd graded piece. -/
def homSheaf (C : Set X) (n : ℕ) : Coeff (fun p : C => Maps p n) where
  pred := Regular
  res := by
    intro V W j F h U hu s
    exact h U (hu.trans j.le) s
  locality := by
    intro V F h U hu s
    apply (degree C (n+1)).locality
    intro p
    obtain ⟨D,hp,i,hd⟩ := h ⟨p.val,hu p.property⟩
    exact ⟨U ⊓ D,⟨p.property,hp⟩,homOfLE inf_le_left,
      hd (U ⊓ D) inf_le_right ((degree C 0).resHom (homOfLE inf_le_left) s)⟩
  zero_mem V := fun U _ _ => (degree C (n+1)).zero_mem U
  add_mem := by
    intro V a b ha hb U hu s
    exact (degree C (n+1)).add_mem (ha U hu s) (hb U hu s)
  neg_mem := by
    intro V a ha U hu s
    exact (degree C (n+1)).neg_mem (ha U hu s)

def germAt (a : (degree C n).group V) (p : V) : Piece p.val n :=
  ⟨a.val p,a.property.2 p⟩

/-- Evaluation on an actual local conormal section. -/
def evaluate (F : (homSheaf C n).group V) (h : U ≤ V) (s : (degree C 0).group U) :
    (degree C (n+1)).group U :=
  ⟨fun p => (F.val ⟨p.val,h p.property⟩ (germAt s p)).val,F.property U h s⟩

end Graded

end System

end
end ANNS.ChapterIV.SmoothCurve
