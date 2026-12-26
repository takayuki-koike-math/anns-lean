module

public import ANNSUedaBridge.Ueda81Trivialization
public import ANNSUedaBridge.Ueda81IdealJets

/-! # ANNS IV.8.1. Ambient-linear morphisms of sheaves and composition with truncation. -/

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

/-- A linear morphism from j⁻¹E into j⁻¹(I/I^(µ+1)). Naturality and
additivity come from the sheaf morphism. The scalar action is that of
all sections of j⁻¹O on each open subset. -/
structure LinearSystem (D : FlatData C J) (n : ℕ) where
  hom : D.extension.sheaf ⟶ (idealJets C n).sheaf
  linear : ∀ (U : Opens C) (a : ambient U) (s : D.extension.group U),
    hom.hom.app (op U) (D.scale a s) =
      jetScale a (hom.hom.app (op U) s)

namespace LinearSystem

variable (F : D.LinearSystem n)

def apply (s : D.extension.group V) : (idealJets C n).group V :=
  F.hom.hom.app (op V) s

theorem natural (h : U ≤ V) (s : D.extension.group V) :
    F.apply (D.extension.resHom (homOfLE h) s) =
      (idealJets C n).resHom (homOfLE h) (F.apply s) :=
  ConcreteCategory.congr_hom (F.hom.hom.naturality (homOfLE h).op) s

theorem apply_scale (a : ambient V) (s : D.extension.group V) :
    F.apply (D.scale a s) = jetScale a (F.apply s) := F.linear V a s

theorem ext {F G : D.LinearSystem n}
    (h : ∀ (V : Opens C) (s : D.extension.group V), F.apply s = G.apply s) : F = G := by
  have eq : F.hom = G.hom := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro s
    exact h V.unop s
  cases F
  cases G
  cases eq
  rfl

def cut (h : m ≤ n) : D.LinearSystem m where
  hom := F.hom ≫ down C h
  linear V a s := by
    change cutJet (F.apply (D.scale a s)) h = jetScale a (cutJet (F.apply s) h)
    rw [apply_scale,cutJet_scale]

theorem cut_apply (h : m ≤ n) (s : D.extension.group U) :
    (F.cut h).apply s = cutJet (F.apply s) h := rfl

theorem cut_hom (h : m ≤ n) : (F.cut h).hom = F.hom ≫ down C h := rfl

theorem cut_comp (h : m ≤ n) {k : ℕ} (l : k ≤ m) :
    (F.cut h).cut l = F.cut (l.trans h) := by
  apply ext
  intro U s
  apply Subtype.ext
  funext p
  rw [cut_apply,cut_apply,cut_apply,cutJet_value,cutJet_value,cutJet_value]
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective ((F.apply s).val p)
  rw [← hf]
  rfl

end LinearSystem

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
