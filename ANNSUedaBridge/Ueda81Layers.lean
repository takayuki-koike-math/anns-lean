module

public import ANNSUedaBridge.Ueda81Specified

/-! # ANNS IV.8.1. Stalks of the graded pieces and their reduced scalar action. -/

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

/-- At a point p this is I^(n+1) / I^(n+2) with its ambient germ action. -/
abbrev Piece (p : C) (n : ℕ) :=
  (RingHom.ker (lower p n)).restrictScalars (Stalk p.val)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]

def ofGerm (p : C) (n : ℕ) (a : Stalk p.val) (ha : a ∈ ideal C p.val ^ (n+1)) :
    Piece p n :=
  ⟨Ideal.Quotient.mk _ a,(lower_eq_zero p _).mpr ⟨a,ha,rfl⟩⟩

theorem rep {p : C} (a : Piece p n) :
    ∃ (f : Stalk p.val) (hf : f ∈ ideal C p.val ^ (n+1)),ofGerm p n f hf = a := by
  obtain ⟨f,hf,he⟩ := (lower_eq_zero p a.val).mp a.property
  exact ⟨f,hf,Subtype.ext he⟩

theorem smul_mk (p : C) (n : ℕ) (z a : Stalk p.val)
    (ha : a ∈ ideal C p.val ^ (n+1)) :
    z • ofGerm p n a ha = ofGerm p n (z * a) (Ideal.mul_mem_left _ z ha) := by
  apply Subtype.ext
  change z • (Ideal.Quotient.mk (ideal C p.val ^ (n+1+1)) a) = Ideal.Quotient.mk _ (z*a)
  rw [Algebra.smul_def,map_mul]
  rfl

theorem annihilated {p : C} (a : Piece p n) {z : Stalk p.val} (hz : z ∈ ideal C p.val) :
    z • a = 0 := by
  obtain ⟨f,hf,rfl⟩ := rep a
  rw [smul_mk]
  apply Subtype.ext
  change Ideal.Quotient.mk (ideal C p.val ^ (n+1+1)) (z * f) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_succ']
  exact Ideal.mul_mem_mul hz hf

theorem reduced_action {p : C} (a : Piece p n) {z w : Stalk p.val}
    (e : Ideal.Quotient.mk (ideal C p.val) z = Ideal.Quotient.mk _ w) :
    z • a = w • a := by
  exact sub_eq_zero.mp ((sub_smul z w a).symm.trans (annihilated a (Ideal.Quotient.eq.mp e)))

end Graded

end System

end
end ANNS.ChapterIV.SmoothCurve
