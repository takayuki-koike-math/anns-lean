module

public import ANNSUedaBridge.Ueda81Ambient

/-! # ANNS IV.8.1. Targets of the linear defining systems and their reductions. -/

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
variable {U V W : Opens C} 

/-- j⁻¹(I/I^(µ+1)), with µ=n+1. -/
def idealJets (C : Set X) (n : ℕ) : Coeff (fun p : C => R p (n+1)) :=
  (jets C (n+1)).kernel fun p =>
    (pointTruncate (E := ℂ × ℂ) C (Nat.zero_le (n+1)) p).toAddMonoidHom

def jetValue (s : (idealJets C n).group U) : S U (n+1) :=
  ⟨s.val,s.property.1⟩

theorem reduces (s : (idealJets C n).group U) (p : U) :
    pointTruncate (E := ℂ × ℂ) C (Nat.zero_le (n+1)) p.val (s.val p) = 0 :=
  s.property.2 p

def jetScale (a : ambient U) (s : (idealJets C n).group U) :
    (idealJets C n).group U := by
  refine ⟨(scalarJet a (n+1) * jetValue s).val,
    (scalarJet a (n+1) * jetValue s).property,?_⟩
  intro p
  change pointTruncate (E := ℂ × ℂ) C (Nat.zero_le (n+1)) p.val
    ((scalarJet a (n+1)).val p * s.val p) = 0
  rw [map_mul,reduces,mul_zero]

def down (C : Set X) (h : m ≤ n) :
    (idealJets C n).sheaf ⟶ (idealJets C m).sheaf := by
  refine (idealJets C n).map (idealJets C m) (fun p =>
    (pointTruncate (E := ℂ × ℂ) C (Nat.succ_le_succ h) p).toAddMonoidHom) ?_
  intro V a ha
  let s : (idealJets C n).group V := ⟨a,ha⟩
  refine ⟨(truncate C (Nat.succ_le_succ h) V (jetValue s)).property,?_⟩
  intro p
  have he := reduces s p
  change pointTruncate (E := ℂ × ℂ) C (Nat.zero_le (m+1)) p.val
    (pointTruncate (E := ℂ × ℂ) C (Nat.succ_le_succ h) p.val (s.val p)) = 0
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (s.val p)
  rw [← hf] at he ⊢
  exact he

def cutJet (s : (idealJets C n).group U) (h : m ≤ n) : (idealJets C m).group U :=
  (down C h).hom.app (op U) s

theorem cutJet_value (s : (idealJets C n).group U) (h : m ≤ n) (p : U) :
    (cutJet s h).val p = pointTruncate (E := ℂ × ℂ) C (Nat.succ_le_succ h) p.val (s.val p) :=
  rfl

theorem cutJet_scale (s : (idealJets C n).group U) (h : m ≤ n) (a : ambient U) :
    cutJet (jetScale a s) h = jetScale a (cutJet s h) := by
  apply Subtype.ext
  funext p
  rw [cutJet_value]
  change pointTruncate (E := ℂ × ℂ) C (Nat.succ_le_succ h) p.val
    ((scalarJet a (n+1)).val p * s.val p) = _
  rw [map_mul]
  rfl

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
