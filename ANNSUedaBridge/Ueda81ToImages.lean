module

public import ANNSUedaBridge.Ueda81LinearMaps

/-! # ANNS IV.8.1. A sheaf morphism is determined by its frame images. -/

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
variable {U V W : Opens C} {D : FlatData C J}

namespace LinearSystem

variable (F : D.LinearSystem n)

def part (i : J) : S (D.line.patches C i) (n+1) := jetValue (F.apply (D.frame i))

theorem local_value (i : J) (h : U ≤ D.line.patches C i) (p : U) :
    (F.apply (D.localFrame i h)).val p = (F.part i).val ⟨p.val,h p.property⟩ :=
  congrArg (fun s : (idealJets C n).group U => s.val p) (F.natural h (D.frame i))

theorem law : D.line.jetLaw C (n+1) F.part := by
  intro i j p hi hj
  let V := D.line.patches C i ⊓ D.line.patches C j
  let q : V := ⟨p,hi,hj⟩
  have eq := congrArg F.apply (D.frame_change (V := V) i j inf_le_left inf_le_right)
  rw [apply_scale] at eq
  have ev := congrArg (fun s : (idealJets C n).group V => s.val q) eq
  change (F.apply (D.localFrame i inf_le_left)).val q =
    Ideal.Quotient.mk _ (D.line.coefficient i j p.val ⟨hi,hj⟩) *
      (F.apply (D.localFrame j inf_le_right)).val q at ev
  rw [local_value,local_value] at ev
  exact ev

def images : D.line.JetSection C (n+1) := ⟨F.part,F.law⟩

theorem images_cut (h : m ≤ n) :
    (F.cut h).images = F.images.cut (Nat.succ_le_succ h) := by
  apply Line.JetSection.ext
  intro i
  apply Subtype.ext
  funext p
  exact cutJet_value (F.apply (D.frame i)) h p

/-- The value on any section in the i-th frame. -/
theorem apply_value (s : D.extension.group V) (p : V)
    (i : J) (hi : p.val ∈ D.line.patches C i) :
    (F.apply s).val p = Ideal.Quotient.mk _ ((s.val p).val ⟨i,hi⟩) *
      (F.images.part i).val ⟨p.val,hi⟩ := by
  let U := V ⊓ D.line.patches C i
  let r : D.extension.group U := D.extension.resHom (homOfLE inf_le_left) s
  let q : U := ⟨p.val,p.property,hi⟩
  have e : F.apply r = (idealJets C n).resHom (homOfLE inf_le_left) (F.apply s) :=
    F.natural inf_le_left s
  conv_lhs at e => rw [← D.expansion r i inf_le_right,apply_scale]
  have he := congrArg (fun a : (idealJets C n).group U => a.val q) e.symm
  change (F.apply s).val p = Ideal.Quotient.mk _ ((s.val p).val ⟨i,hi⟩) *
      (F.apply (D.localFrame i inf_le_right)).val q at he
  rw [local_value] at he
  exact he

theorem images_injective : Injective (images (D := D) (n := n)) := by
  intro F G e
  apply ext
  intro V s
  apply Subtype.ext
  funext p
  obtain ⟨i,hi⟩ := D.line.covers_patches D.cover p.val
  rw [F.apply_value s p i hi,G.apply_value s p i hi,e]

end LinearSystem

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
