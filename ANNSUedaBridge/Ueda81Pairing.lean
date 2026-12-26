module

public import ANNSUedaBridge.Ueda81Layers

/-! # ANNS IV.8.1. Canonical multiplication of graded pieces on the curve. -/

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

theorem prod_mem {f g : Stalk p.val}
    (hf : f ∈ ideal C p.val ^ (n+1)) (hg : g ∈ ideal C p.val ^ (0+1)) :
    f * g ∈ ideal C p.val ^ (n+1+1) := by
  rw [pow_succ]
  exact Ideal.mul_mem_mul hf (by simpa only [zero_add,pow_one] using hg)

def product (a : Piece p n) (b : Piece p 0) : Piece p (n+1) :=
  ofGerm p (n+1) ((rep a).choose * (rep b).choose)
    (prod_mem (p := p) (rep a).choose_spec.choose (rep b).choose_spec.choose)

theorem product_mk (f g : Stalk p.val)
    (hf : f ∈ ideal C p.val ^ (n+1)) (hg : g ∈ ideal C p.val ^ (0+1)) :
    product (ofGerm p n f hf) (ofGerm p 0 g hg) =
      ofGerm p (n+1) (f*g) (prod_mem (p := p) hf hg) := by
  let a := ofGerm p n f hf
  let b := ofGerm p 0 g hg
  let u := (rep a).choose
  let v := (rep b).choose
  have hu : u - f ∈ ideal C p.val ^ (n+1+1) :=
    Ideal.Quotient.eq.mp (congrArg Subtype.val (rep a).choose_spec.choose_spec)
  have hv : v - g ∈ ideal C p.val ^ (0+1+1) :=
    Ideal.Quotient.eq.mp (congrArg Subtype.val (rep b).choose_spec.choose_spec)
  have hv' : v ∈ ideal C p.val ^ (0+1) := (rep b).choose_spec.choose
  rw [zero_add,pow_one] at hv'
  apply Subtype.ext
  change Ideal.Quotient.mk (ideal C p.val ^ (n+1+1+1)) (u*v) = Ideal.Quotient.mk _ (f*g)
  apply Ideal.Quotient.eq.mpr
  rw [show u*v - f*g = (u-f)*v + f*(v-g) by ring]
  apply Ideal.add_mem
  · rw [pow_succ]
    exact Ideal.mul_mem_mul hu hv'
  · rw [show n+1+1+1 = n+1+(0+1+1) by omega,pow_add]
    exact Ideal.mul_mem_mul hf hv

theorem product_value (a : Piece p n) (b : Piece p 0) (f g : Stalk p.val)
    (hf : Ideal.Quotient.mk _ f = a.val) (hg : Ideal.Quotient.mk _ g = b.val) :
    (product a b).val = Ideal.Quotient.mk _ (f*g) := by
  have ha : f ∈ ideal C p.val ^ (n+1) :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((congrArg (lower p n) hf).trans a.property)
  have hb : g ∈ ideal C p.val ^ (0+1) :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((congrArg (lower p 0) hg).trans b.property)
  rw [← show ofGerm p n f ha = a from Subtype.ext hf,
    ← show ofGerm p 0 g hb = b from Subtype.ext hg,product_mk]
  rfl

end Graded

end System

end
end ANNS.ChapterIV.SmoothCurve
