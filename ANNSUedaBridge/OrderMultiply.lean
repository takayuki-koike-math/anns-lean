module

public import ANNSUedaBridge.OrderConormal

/-! # ANNS IV.8.3. Multiplication by the local equation to degree n+1. -/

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
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
namespace System
variable {J : Type} {Ω : Set X} {m n : ℕ} (A : System C J Ω)
namespace Power

variable (p : C) (i : J) (hi : p ∈ A.W i)
def multiply (n : ℕ) (f : R p 0) : R p (n+1) :=
  Ideal.Quotient.mk _ (germ A.toCover i p.val hi ^ (n+1) *
    (Ideal.Quotient.mk_surjective f).choose)

theorem multiply_mk (n : ℕ) (a : Stalk p.val) :
    multiply A p i hi n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (germ A.toCover i p.val hi ^ (n+1) * a) := by
  let f : R p 0 := Ideal.Quotient.mk _ a
  let b := (Ideal.Quotient.mk_surjective f).choose
  have hb : b - a ∈ ideal C p.val ^ (0+1) :=
    Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective f).choose_spec
  apply Ideal.Quotient.eq.mpr
  rw [← mul_sub,pow_succ (centerStalkIdeal _ _ _) (n+1)]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (germ_mem A.toCover i p.val ⟨p.property,hi⟩) _)
    (by simpa only [zero_add,pow_one] using hb)

def mult (n : ℕ) : R p 0 →+ R p (n+1) where
  toFun := multiply A p i hi n
  map_zero' := by
    have he := multiply_mk A p i hi n 0
    rw [map_zero,mul_zero,map_zero] at he
    exact he
  map_add' := by
    intro a b
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add,multiply_mk,multiply_mk,multiply_mk,mul_add,map_add]

theorem mult_mk (n : ℕ) (a : Stalk p.val) :
    mult A p i hi n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (germ A.toCover i p.val hi ^ (n+1) * a) :=
  multiply_mk A p i hi n a

theorem mult_injective (h : interior C = ∅) (n : ℕ) :
    Injective (mult A p i hi n) := by
  intro a b e
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [mult_mk,mult_mk] at e
  have he := Ideal.Quotient.eq.mp e
  rw [← mul_sub,Line.GlobalJet.cancel_power _ (germ A.toCover i p.val hi) (A.generates i _ ⟨p.property,hi⟩)
    (cancel_germ h _ _ _ _)] at he
  exact Ideal.Quotient.eq.mpr (by simpa only [zero_add,pow_one] using he)

end Power
end System

end
end ANNS.ChapterIV.SmoothCurve
