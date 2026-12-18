module

public import Oka.ClassChangeSplit

/-! A projection to cycles and a surjection to their cohomology, keeping track of boundaries. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J T : Type}
variable [AddCommGroup T] [Module R T]
variable {A : (I → R) →ₗ[R] (J → R)}

structure CycleModel (A : (I → R) →ₗ[R] (J → R))
    (T : Type) [AddCommGroup T] [Module R T] where
  project : (J → R) →ₗ[R] (J → R)
  classOf : (J → R) →ₗ[R] T
  onto : Function.Surjective classOf
  fixes : ∀ x, project (A x) = A x
  respects : ∀ x, classOf (project x) = classOf x
  exact : ∀ x, classOf x = 0 ↔ project x ∈ A.range

theorem CycleModel.boundary (r : CycleModel A T) (x : I → R) :
    r.classOf (A x) = 0 :=
  (r.exact _).mpr ⟨x,(r.fixes x).symm⟩
end Oka.Grauert.Perfect
