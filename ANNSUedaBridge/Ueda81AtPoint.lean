module

public import ANNSUedaBridge.Ueda81Actions

/-! # ANNS IV.8.1. Every homomorphism of the two layers is multiplication by a unique graded germ. -/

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

variable (A) (p : C) (i : J) (hi : p ∈ A.W i)

def basis (A : System C J Ω) (p : C) (i : J) (hi : p ∈ A.W i) : Piece p 0 :=
  ofGerm p 0 (germ A.toCover i p.val hi)
    (by simpa only [zero_add,pow_one] using germ_mem A.toCover i p.val ⟨p.property,hi⟩)

theorem basis_span (v : Piece p 0) :
    ∃ z : Stalk p.val, z • basis A p i hi = v := by
  obtain ⟨f,hf,rfl⟩ := rep v
  have hv : f ∈ ideal C p.val := by simpa only [zero_add,pow_one] using hf
  have gen : ideal C p.val = Ideal.span {germ A.toCover i p.val hi} :=
    (A.generates i p.val ⟨p.property,hi⟩).symm
  rw [gen,Ideal.mem_span_singleton] at hv
  obtain ⟨z,hz⟩ := hv
  refine ⟨z,?_⟩
  unfold basis
  rw [smul_mk]
  apply Subtype.ext
  exact congrArg (Ideal.Quotient.mk _) ((mul_comm z _).trans hz.symm)

def term (n : ℕ) (f : R p 0) : Piece p n :=
  ⟨Power.mult A p i hi n f, Power.mult_lower A p i hi n f⟩

theorem act_term (n : ℕ) (f : R p 0) :
    act (term A p i hi n f) (basis A p i hi) = term A p i hi (n+1) f := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective f
  apply Subtype.ext
  change (product (term A p i hi n _) (basis A p i hi)).val = Power.mult A p i hi (n+1) _
  let w := germ A.toCover i p.val hi
  rw [product_value _ _ (w^(n+1)*z) w (Power.mult_mk A p i hi n z).symm rfl,
    Power.mult_mk,pow_succ _ (n+1)]
  exact congrArg (Ideal.Quotient.mk _) (mul_right_comm _ _ _)

include A i hi in
theorem act_injective (h : interior C = ∅) (n : ℕ) :
    Injective (act (p := p) (n := n)) := by
  intro a b e
  obtain ⟨f,hf⟩ := Power.mult_surj A p i hi a.val a.property
  obtain ⟨g,hg⟩ := Power.mult_surj A p i hi b.val b.property
  have eq := congrArg (fun z : Maps p n => z (basis A p i hi)) e
  change act a _ = act b _ at eq
  rw [← show term A p i hi n f = a from Subtype.ext hf,
    ← show term A p i hi n g = b from Subtype.ext hg,act_term,act_term] at eq
  have he : f = g := Power.mult_injective A p i hi h (n+1) (congrArg Subtype.val eq)
  exact Subtype.ext (hf.symm.trans ((congrArg (Power.mult A p i hi n) he).trans hg))

theorem act_of_image (F : Maps p n) (f : R p 0)
    (eq : Power.mult A p i hi (n+1) f = (F (basis A p i hi)).val) :
    act (term A p i hi n f) = F := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := basis_span A p i hi v
  rw [map_smul,map_smul,act_term,show term A p i hi (n+1) f = F _ from Subtype.ext eq]

end Graded

end System

end
end ANNS.ChapterIV.SmoothCurve
