module

public import ANNSUedaBridge.Ueda81Frames

/-! # ANNS IV.8.1. Local sections of the ambient structure sheaf along C. -/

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

variable {V U : Opens C}

def ambientValue (A : Representative (E := ℂ × ℂ) C U) (p : U) : Stalk p.val.val :=
  Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic p.val (A.contains p)

def ambientPre (C : Set X) :
    TopCat.PrelocalPredicate (X := TopCat.of C) (fun p : C => Stalk p.val) where
  pred {U} s := ∃ A : Representative (E := ℂ × ℂ) C U,ambientValue A = s
  res i s hs := by
    obtain ⟨A,rfl⟩ := hs
    exact ⟨A.restrict i,rfl⟩

/-- The sections of j⁻¹O are locally represented by holomorphic functions
on neighborhoods in X. -/
def ambient (U : Opens C) : Subring ((p : U) → Stalk p.val.val) where
  carrier := {s | (ambientPre C).sheafify.pred (U := U) s}
  zero_mem' := by
    apply TopCat.PrelocalPredicate.sheafifyOf (P := ambientPre C)
    exact ⟨Conormal.ScalarRepresentative.const C U 0,rfl⟩
  one_mem' := by
    apply TopCat.PrelocalPredicate.sheafifyOf (P := ambientPre C)
    exact ⟨Conormal.ScalarRepresentative.const C U 1,rfl⟩
  add_mem' {a b} ha hb := by
    apply (ambientPre C).sheafify_inductionOn₂'
      (ambientPre C) (ambientPre C) (fun a b => a + b) ?_ ha hb
    intro V W u v hu hv
    obtain ⟨A,rfl⟩ := hu
    obtain ⟨B,rfl⟩ := hv
    exact ⟨A.add B,rfl⟩
  mul_mem' {a b} ha hb := by
    apply (ambientPre C).sheafify_inductionOn₂'
      (ambientPre C) (ambientPre C) (fun a b => a * b) ?_ ha hb
    intro V W u v hu hv
    obtain ⟨A,rfl⟩ := hu
    obtain ⟨B,rfl⟩ := hv
    exact ⟨A.mul B,rfl⟩
  neg_mem' {a} ha := by
    apply (ambientPre C).sheafify_inductionOn' (fun a => -a) ?_ ha
    intro V u hu
    obtain ⟨A,rfl⟩ := hu
    exact ⟨A.neg,rfl⟩

def scalars (C : Set X) : Coeff (fun p : C => Stalk p.val) where
  toLocalPredicate := (ambientPre C).sheafify
  zero_mem U := (ambient U).zero_mem
  add_mem {U} {_ _} ha hb := (ambient U).add_mem ha hb
  neg_mem {U} {_} ha := (ambient U).neg_mem ha

def restrictScalar (h : U ≤ V) (a : ambient V) : ambient U :=
  ⟨fun p => a.val ⟨p.val,h p.property⟩,(scalars C).res (homOfLE h) _ a.property⟩

def scalarJet (a : ambient U) (n : ℕ) : S U n := by
  refine ⟨fun p => Ideal.Quotient.mk _ (a.val p),?_⟩
  have ha : (ambientPre C).sheafify.pred (U := U) a.val := a.property
  intro p
  obtain ⟨V,hp,i,A,e⟩ := ha p
  refine ⟨V,hp,i,A,?_⟩
  exact congrArg (fun g : (p : V) → Stalk p.val.val =>
    (fun p : V => Ideal.Quotient.mk (ideal C p.val.val ^ (n+1)) (g p))) e

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
