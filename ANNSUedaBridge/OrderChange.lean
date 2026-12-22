module

public import ANNSUedaBridge.OrderMultiply

/-! # ANNS IV.8.3. Local range and change of conormal frame. -/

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

theorem mult_lower (n : ℕ) (f : R p 0) : lower p n (mult A p i hi n f) = 0 := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [mult_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (germ_mem A.toCover i p.val ⟨p.property,hi⟩) _))

theorem mult_surj (a : R p (n+1)) (ha : lower p n a = 0) :
    ∃ f,mult A p i hi n f = a := by
  obtain ⟨b,hb,rfl⟩ := (lower_eq_zero p a).mp ha
  have hg : ideal C p.val = Ideal.span {germ A.toCover i p.val hi} :=
    (A.generates i p.val ⟨p.property,hi⟩).symm
  rw [hg,Ideal.span_singleton_pow] at hb
  obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨_,mult_mk A p i hi n x⟩

variable [T2Space X] (h : interior C = ∅)
include h in
theorem mult_change (ha : A.Order 1) (j : J) (hj : p ∈ A.W j) (n : ℕ) (f : R p 0) :
    mult A p j hj n (change A n i j p * f) = mult A p i hi n f := by
  let g := A.pGerm h i j p.val ⟨hi,hj⟩ * scalar p.val (A.transition i j p.val)
  let q := Ideal.Quotient.mk (ideal C p.val ^ (0+1))
  have hq : q (A.pGerm h i j p.val ⟨hi,hj⟩) = q 1 := Ideal.Quotient.eq.mpr
    (A.comparison_vanishes ⟨p.property,hi,hj⟩ h ha)
  have hg : change A n i j p = q (g^(n+1)) := by
    unfold g
    rw [map_pow,map_mul,hq,map_one,one_mul]
    rfl
  have he : germ A.toCover i p.val hi = g * germ A.toCover j p.val hj := by
    unfold g
    rw [mul_assoc]
    exact A.comparison_relation h i j p.val ⟨hi,hj⟩
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective f
  unfold q at *
  rw [hg,← map_mul,mult_mk,mult_mk,he,mul_pow g (germ A.toCover j p.val hj),
    mul_comm (g^(n+1)) (germ A.toCover j p.val hj ^ (n+1)),mul_assoc]

end Power
end System

end
end ANNS.ChapterIV.SmoothCurve
