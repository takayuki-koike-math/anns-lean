module

public import Oka.ClassFreeModel

/-! Projectivity of cohomology splits the incoming boundary matrix. -/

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

theorem CycleModel.split [Finite J] (r : CycleModel A T) [Module.Projective R T] :
    Split A := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property r.classOf LinearMap.id r.onto
  let d := r.project.comp (LinearMap.id - s.comp r.classOf)
  have e (x) : d x ∈ A.range := by
    apply (r.exact _).mp
    change r.classOf (x - s (r.classOf x)) = 0
    rw [map_sub,show r.classOf (s (r.classOf x)) = r.classOf x from
      LinearMap.congr_fun hs _,sub_self]
  obtain ⟨g,hg⟩ := Module.projective_lifting_property A.rangeRestrict
    (d.codRestrict A.range e) (LinearMap.range_eq_top.mp A.range_rangeRestrict)
  refine ⟨g,fun x => ?_⟩
  have m : A (g (A x)) = d (A x) :=
    congrArg Subtype.val (LinearMap.congr_fun hg (A x))
  rw [m]
  change r.project (A x - s (r.classOf (A x))) = A x
  rw [r.boundary,map_zero,sub_zero,r.fixes]
end Oka.Grauert.Perfect
