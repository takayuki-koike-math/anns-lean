module

public import ANNSUedaBridge.OrderPresentation
public import ANNSUedaBridge.GermTransform

/-! # ANNS IV.6.10. Scalar action on the degree sheaf. -/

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
namespace Line
variable {m n : ℕ} {I J K H : Type} {U : J → Set X} {P : Line U}

namespace InfinitesimalLayer

def scale (n : ℕ) (z : ℂ) (p : C) : R p (n+1) →+ R p (n+1) :=
  AddMonoidHom.mulLeft (Ideal.Quotient.mk _ (scalar p.val z))

theorem scale_section (n : ℕ) (z : ℂ) {V : Opens C} {b : (p : V) → R p.val (n+1)}
    (hb : (degree C n).pred b) :
    (degree C n).pred (U := V) (fun p => scale n z p.val (b p)) := by
  obtain ⟨ha,h⟩ := (degree_test _).mp hb
  refine (degree_test _).mpr ⟨?_,?_⟩
  · let k : S V (n+1) := representativeSection (Conormal.ScalarRepresentative.const C V z) _
    exact local_mul C _ k.property ha
  intro p
  change lower p.val n (Ideal.Quotient.mk _ (scalar p.val.val z) * b p) = 0
  rw [map_mul,h,mul_zero]

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem scale_product (n : ℕ) (z w : ℂ) (p : C) (a : R p (n+1)) :
    scale n z p (scale n w p a) = scale n (z*w) p a := by
  let c : ℂ →+* R p (n+1) :=
    (Ideal.Quotient.mk _).comp (holomorphicConstant 𝓘(ℂ,ℂ × ℂ) {p.val})
  change c z * (c w * a) = c (z*w) * a
  rw [map_mul,mul_assoc]

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem scale_one (n : ℕ) (p : C) (a : R p (n+1)) : scale n 1 p a = a := by
  let c : ℂ →+* R p (n+1) :=
    (Ideal.Quotient.mk _).comp (holomorphicConstant 𝓘(ℂ,ℂ × ℂ) {p.val})
  change c 1 * a = a
  rw [map_one,one_mul]

def act (C : Set X) (n : ℕ) (z : ℂ) :=
  (degree C n).map (degree C n) (scale n z) (scale_section n z)

end InfinitesimalLayer
end Line

end
end ANNS.ChapterIV.SmoothCurve
