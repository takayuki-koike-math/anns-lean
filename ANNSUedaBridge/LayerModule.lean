module

public import ANNSUedaBridge.LayerLaws

/-! # ANNS IV.6.13. The graded pieces are modules over the reduced 0-jets. -/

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


@[instance_reducible] def module (U : Opens C) (n : ℕ) : Module (S U 0) (H U n) where
  smul := smul
  one_smul a := Subtype.ext (funext fun p => product_one (value_zero a p))
  mul_smul r s a := Subtype.ext (funext fun p => product_mul (value_zero a p) _ _)
  zero_smul a := Subtype.ext (funext fun p => product_zero_left (value_zero a p))
  add_smul r s a := Subtype.ext (funext fun p => product_add (value_zero a p) _ _)
  smul_zero r := by
    apply Subtype.ext
    funext p
    change product (r.val p) (0 : R p.val (n+1)) = 0
    rw [product,mul_zero]
  smul_add r a b := by
    apply Subtype.ext
    funext p
    change product (r.val p) (a.val p + b.val p) =
      product (r.val p) (a.val p) + product (r.val p) (b.val p)
    exact mul_add _ _ _

attribute [local instance] module

theorem smul_point (s : S U 0) (a : H U n) (x : U) :
    (s • a : H U n).val x = product (s.val x) (a.val x) := rfl

theorem smul_lift (s : S U 0) (a : H U n) (x : U)
    (t : Stalk x.val.val) (ht : FormalCoefficient.quotient x.val 0 t = s.val x) :
    (s • a : H U n).val x = FormalCoefficient.quotient x.val (n+1) t * a.val x := by
  rw [smul_point,← ht,product_lift (value_zero a x)]

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
