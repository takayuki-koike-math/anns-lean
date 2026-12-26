module

public import ANNSUedaBridge.Ueda81Pairing

/-! # ANNS IV.8.1. The graded product as a linear homomorphism from the conormal line. -/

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
omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
variable {p : C}

/-- Hom_{O_C,p}(I/I², I^(n+2)/I^(n+3)). Germ scalars act through
the reduced point ring by reduced_action. -/
abbrev Maps (p : C) (n : ℕ) := Piece p 0 →ₗ[Stalk p.val] Piece p (n+1)

theorem product_add (a : Piece p n) (b c : Piece p 0) :
    product a (b + c) = product a b + product a c := by
  obtain ⟨f,hf,rfl⟩ := rep a
  obtain ⟨g,hg,rfl⟩ := rep b
  obtain ⟨v,hv,rfl⟩ := rep c
  apply Subtype.ext
  rw [product_value _ _ f (g+v) rfl (by rw [map_add]; rfl),product_mk,product_mk]
  rw [mul_add,map_add]
  rfl

theorem add_product (a b : Piece p n) (c : Piece p 0) :
    product (a+b) c = product a c + product b c := by
  obtain ⟨f,hf,rfl⟩ := rep a
  obtain ⟨g,hg,rfl⟩ := rep b
  obtain ⟨v,hv,rfl⟩ := rep c
  apply Subtype.ext
  rw [product_value _ _ (f+g) v (by rw [map_add]; rfl) rfl,product_mk,product_mk]
  rw [add_mul,map_add]
  rfl

def act (a : Piece p n) : Maps p n where
  toFun := product a
  map_add' := product_add a
  map_smul' z b := by
    obtain ⟨f,hf,rfl⟩ := rep a
    obtain ⟨g,hg,rfl⟩ := rep b
    change product _ (z • ofGerm p 0 g hg) = z • product _ _
    rw [smul_mk,product_mk,product_mk,smul_mk]
    apply Subtype.ext
    exact congrArg (Ideal.Quotient.mk _) (mul_left_comm f z g)

theorem act_add (a b : Piece p n) : act (a+b) = act a + act b :=
  LinearMap.ext (add_product a b)

theorem act_zero : act (0 : Piece p n) = 0 := by
  apply LinearMap.ext
  intro b
  obtain ⟨g,hg,rfl⟩ := rep b
  apply Subtype.ext
  change (product (0 : Piece p n) (ofGerm p 0 g hg)).val = 0
  rw [product_value _ _ 0 g (by rw [map_zero]; rfl) rfl,zero_mul,map_zero]

end Graded

end System

end
end ANNS.ChapterIV.SmoothCurve
