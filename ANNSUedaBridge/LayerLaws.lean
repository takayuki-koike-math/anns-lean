module

public import ANNSUedaBridge.LayerRegular

/-! # ANNS IV.6.13. The action factors through the reduced ring at each point. -/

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


omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
theorem product_one {a : R p (n+1)} (h : lower p n a = 0) :
    product 1 a = a := by
  have e := product_lift h 1
  rwa [map_one,map_one,one_mul] at e

theorem product_zero_left {a : R p (n+1)} (h : lower p n a = 0) :
    product 0 a = 0 := by
  have e := product_lift h 0
  rwa [map_zero,map_zero,zero_mul] at e

theorem product_add {a : R p (n+1)} (h : lower p n a = 0) (r s : R p 0) :
    product (r+s) a = product r a + product s a := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective s
  have e := product_lift h (u+v)
  rw [map_add,map_add,add_mul,← product_lift h,← product_lift h] at e
  exact e

theorem product_mul {a : R p (n+1)} (h : lower p n a = 0) (r s : R p 0) :
    product (r*s) a = product r (product s a) := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective s
  have e := product_lift h (u*v)
  rw [map_mul,map_mul,mul_assoc,← product_lift h,← product_lift (product_zero h _)] at e
  exact e

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
