module

public import ANNSUedaBridge.NeighborhoodPicLaws

/-! # ANNS IV.6.9, IV.7.3. The analytic Picard group of a neighborhood germ. -/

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
  {C : Set X} {p : X}

namespace AnalyticPicard

def germSetoid (C : Set X) : Setoid (Atlas C) where
  r := Atlas.Same
  iseqv := ⟨Atlas.same_refl,Atlas.Same.symm,Atlas.Same.trans⟩

/-- Holomorphic line atlases modulo isomorphism on a neighborhood of C. -/
def Picard (C : Set X) := Quotient (germSetoid C)

def Atlas.classOf (A : Atlas C) : Picard C := Quotient.mk (germSetoid C) A

theorem Atlas.class_eq {A B : Atlas C} : A.classOf = B.classOf ↔ A.Same B :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

instance : Mul (Picard C) where
  mul := Quotient.lift₂ (fun A B => (A.tensor B).classOf)
    (fun _ _ _ _ h k => Atlas.class_eq.mpr (Atlas.Same.tensor h k))

instance : One (Picard C) := ⟨(Atlas.trivial C).classOf⟩

instance : Inv (Picard C) where
  inv := Quotient.lift (fun A => A.dual.classOf)
    (fun _ _ h => Atlas.class_eq.mpr (Atlas.Same.dual h))

instance : CommGroup (Picard C) where
  mul_assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro A B D
    exact Atlas.class_eq.mpr (A.tensor_assoc B D)
  one_mul x := by
    refine Quotient.inductionOn x ?_
    intro A
    exact Atlas.class_eq.mpr A.trivial_tensor
  mul_one x := by
    refine Quotient.inductionOn x ?_
    intro A
    exact Atlas.class_eq.mpr ((A.tensor_comm _).trans A.trivial_tensor)
  inv_mul_cancel x := by
    refine Quotient.inductionOn x ?_
    intro A
    exact Atlas.class_eq.mpr A.dual_tensor
  mul_comm x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro A B
    exact Atlas.class_eq.mpr (A.tensor_comm B)

theorem Atlas.class_eq_one (A : Atlas C) : A.classOf = 1 ↔ A.line.TrivialNear C :=
  Atlas.class_eq.trans A.trivial_iff

theorem Atlas.class_mul (A B : Atlas C) :
    (A.tensor B).classOf = A.classOf * B.classOf := rfl

theorem Atlas.class_inv (A : Atlas C) : A.dual.classOf = A.classOf⁻¹ := rfl

end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
