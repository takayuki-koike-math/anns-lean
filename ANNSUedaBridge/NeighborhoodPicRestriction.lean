module

public import ANNSUedaBridge.NeighborhoodPicTrivial

/-! # ANNS IV.6.9, IV.7.3. The restriction homomorphism and its kernel. -/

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

namespace AnalyticPicard
namespace Atlas
variable (A B D : Atlas C)

theorem image_trivial {A : Atlas C} (h : A.Same (trivial C)) : A.image = 1 :=
  A.line.formal_of_trivial A.covers (A.trivial_iff.mp h)

theorem image_dual : A.dual.image = A.image⁻¹ := by
  have h := image_trivial A.dual_tensor
  rw [image_tensor] at h
  exact eq_inv_of_mul_eq_one_left h

theorem image_congr {A B : Atlas C} (h : A.Same B) : A.image = B.image := by
  have he := image_trivial (((same_refl B.dual).tensor h).trans B.dual_tensor)
  rw [image_tensor,image_dual,inv_mul_eq_one] at he
  exact he.symm

end Atlas

/-- Formula (305). Completion sends a germ of holomorphic line bundles to
the class of its completed line sheaf in the formal Picard group. -/
def rho (C : Set X) : Picard C →* LineClass (E := ℂ × ℂ) C where
  toFun := Quotient.lift Atlas.image (fun _ _ h => Atlas.image_congr h)
  map_one' := Atlas.image_trivial (Atlas.same_refl (Atlas.trivial C))
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro A B
    exact Atlas.image_tensor A B

theorem rho_class (A : Atlas C) : rho C A.classOf = A.line.formalClass A.covers := rfl

theorem rho_ker (A : Atlas C) :
    A.classOf ∈ (rho C).ker ↔ Nonempty (A.line.FormalFrame C) :=
  A.line.formal_iff A.covers

theorem fplb_iff : Line.FPLB C ↔ Injective (rho C) := by
  constructor
  · intro h
    apply (injective_iff_map_eq_one (rho C)).mpr
    intro x
    refine Quotient.inductionOn x ?_
    intro A hx
    exact A.class_eq_one.mpr (h A.line A.covers hx)
  intro h J U L hc e
  let A := Atlas.ofLine L hc
  apply A.class_eq_one.mp
  exact h (e.trans (map_one (rho C)).symm)

end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
