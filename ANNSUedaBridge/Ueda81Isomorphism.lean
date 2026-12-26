module

public import ANNSUedaBridge.Ueda81Realize

/-! # ANNS IV.8.1. Equivalence between prescribed linear morphisms and frame data. -/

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

/-- A defining-function system of order µ=n+1 in sheaf-morphism form.
Its entire reduction modulo I² is the fixed comparison. -/
def DefiningMap (D : FlatData C J) (n : ℕ) :=
  {F : D.LinearSystem n // F.cut (Nat.zero_le n) = D.firstMorphism}

namespace DefiningMap

variable (F : D.DefiningMap n)

def hom : D.extension.sheaf ⟶ (idealJets C n).sheaf := F.val.hom

theorem reduction : F.hom ≫ down C (Nat.zero_le n) = D.firstMorphism.hom :=
  congrArg LinearSystem.hom F.property

def toJet : D.DefiningJet n := by
  refine ⟨F.val.images,?_⟩
  have e := congrArg LinearSystem.images F.property
  rw [LinearSystem.images_cut,firstMorphism_images] at e
  exact e

def ofJet (s : D.DefiningJet n) : D.DefiningMap n :=
  ⟨s.realize,s.reduction⟩

theorem ofJet_toJet : ofJet F.toJet = F := by
  apply Subtype.ext
  apply LinearSystem.images_injective
  exact F.toJet.realize_images

theorem toJet_ofJet (s : D.DefiningJet n) : (ofJet s).toJet = s :=
  Subtype.ext s.realize_images

def equivalence (D : FlatData C J) (n : ℕ) : D.DefiningMap n ≃ D.DefiningJet n where
  toFun := toJet
  invFun := ofJet
  left_inv := ofJet_toJet
  right_inv := toJet_ofJet

def cut (G : D.DefiningMap (n+1)) : D.DefiningMap n :=
  ⟨G.val.cut (Nat.le_succ n),by rw [LinearSystem.cut_comp];exact G.property⟩

theorem cut_hom (G : D.DefiningMap (n+1)) :
    G.cut.hom = G.hom ≫ down C (Nat.le_succ n) := rfl

theorem cut_toJet (G : D.DefiningMap (n+1)) :
    G.cut.toJet = G.toJet.cut := Subtype.ext (G.val.images_cut (Nat.le_succ n))

theorem hom_injective : Injective (hom (D := D) (n := n)) := by
  intro F G e
  apply Subtype.ext
  apply LinearSystem.ext
  intro U s
  exact congrArg (fun a : D.extension.sheaf ⟶ (idealJets C n).sheaf =>
    a.hom.app (op U) s) e

theorem lift_iff : F.toJet.Lifts ↔
    ∃ G : D.DefiningMap (n+1), G.hom ≫ down C (Nat.le_succ n) = F.hom := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨ofJet t,?_⟩
    rw [← cut_hom]
    apply congrArg hom
    apply (equivalence D n).injective
    change (ofJet t).cut.toJet = F.toJet
    rw [cut_toJet,toJet_ofJet,ht]
  rintro ⟨G,hg⟩
  refine ⟨G.toJet,?_⟩
  rw [← cut_toJet]
  exact congrArg toJet (hom_injective hg)

end DefiningMap

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
