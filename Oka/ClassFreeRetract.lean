module

public import Oka.ClassFreeLift

/-! The quotient by split boundaries is a direct summand of the finite free row module. -/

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

theorem CycleModel.section_of_split (r : CycleModel A T) (s : Split A) :
    ∃ l : T →ₗ[R] (J → R), r.classOf.comp l = LinearMap.id := by
  obtain ⟨g,hg⟩ := s
  let d := (LinearMap.id - A.comp g).comp r.project
  have t : r.classOf.ker ≤ d.ker := by
    intro x hx
    obtain ⟨y,hy⟩ := (r.exact x).mp hx
    change r.project x - A (g (r.project x)) = 0
    rw [← hy,hg,sub_self]
  let u := LinearMap.liftOfSurjective r.onto (M₃ := J → R)
  let l := u ⟨d,t⟩
  have e : l.comp r.classOf = d :=
    congrArg Subtype.val (u.symm_apply_apply ⟨d,t⟩)
  refine ⟨l,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := r.onto y
  change r.classOf ((l.comp r.classOf) x) = r.classOf x
  rw [e]
  change r.classOf (r.project x - A (g (r.project x))) = _
  rw [map_sub,r.boundary,sub_zero,r.respects]

theorem CycleModel.projective_iff [Finite J] (r : CycleModel A T) :
    Module.Projective R T ↔ Split A := by
  refine ⟨fun _ => r.split,fun s => ?_⟩
  obtain ⟨l,hl⟩ := r.section_of_split s
  exact Module.Projective.of_split l r.classOf hl
end Oka.Grauert.Perfect
