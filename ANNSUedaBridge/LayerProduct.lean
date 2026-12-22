module

public import ANNSUedaBridge.KernelLinear
public import ANNSUedaBridge.CenterLocalFrame

/-! # ANNS IV.6.13. Multiplication on a graded piece by reduced scalars ignores the choice of lift. -/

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


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer
namespace Center.Layer
set_option maxHeartbeats 240000
set_option Elab.async false
variable {J : Type} {Ω : Set X} {U V W : Opens C} {n : ℕ} {p : C}

abbrev H (U : Opens C) (n : ℕ) := ↥((degree C n).group U)

def product (r : R p 0) (a : R p (n+1)) : R p (n+1) :=
  FormalCoefficient.quotient p (n+1) (Ideal.Quotient.mk_surjective r).choose * a

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem product_lift {a : R p (n+1)} (h : lower p n a = 0)
    (t : Stalk p.val) :
    product (FormalCoefficient.quotient p 0 t) a = FormalCoefficient.quotient p (n+1) t * a := by
  let r := FormalCoefficient.quotient p 0 t
  let u := (Ideal.Quotient.mk_surjective r).choose
  have h0 : u-t ∈ ideal C p.val ^ (0+1) :=
    Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective r).choose_spec
  rw [zero_add,pow_one] at h0
  obtain ⟨s,hs,rfl⟩ := (lower_eq_zero p a).mp h
  change Ideal.Quotient.mk _ u * Ideal.Quotient.mk _ s =
    Ideal.Quotient.mk _ t * Ideal.Quotient.mk _ s
  rw [← map_mul,← map_mul,Ideal.Quotient.eq,← sub_mul,pow_succ']
  exact Ideal.mul_mem_mul h0 hs

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem product_zero {a : R p (n+1)} (h : lower p n a = 0) (r : R p 0) :
    lower p n (product r a) = 0 := by
  rw [product,map_mul,h,mul_zero]

theorem value_zero (a : H U n) (q : U) : lower q.val n (a.val q) = 0 :=
  (degree_test _).mp a.property |>.2 q

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
