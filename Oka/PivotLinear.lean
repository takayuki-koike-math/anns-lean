module

public import Oka.MatrixCutSplit

/-! Surjective reductions, right inverses and splitting a map by projecting its image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R k : Type} [CommRing R] [Field k] {I J K : Type}
variable {c : k →+* R} {ε : R →+* k}
variable {A : (I → R) →ₗ[R] (J → R)} {a : (I → k) →ₗ[k] (J → k)}

theorem Evaluates.onto [Finite J] (h : ε.comp c = RingHom.id k)
    (e : RingHom.ker ε ≤ Ring.jacobson R) (u : Evaluates ε A a)
    (s : Function.Surjective a) : Function.Surjective A := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top e ?_
  intro v _
  obtain ⟨w,hw⟩ := (u.range h v).mpr ((LinearMap.range_eq_top.mpr s).symm ▸
    (show sendRow ε v ∈ (⊤ : Submodule k (J → k)) from trivial))
  refine Submodule.mem_sup.mpr ⟨A w,⟨w,rfl⟩,v - A w,?_,add_sub_cancel _ _⟩
  exact Inside.maps_into LinearMap.id hw

theorem Evaluates.project (u : Evaluates ε A a) (e : K → J) :
    Evaluates ε ((LinearMap.funLeft R R e).comp A) ((LinearMap.funLeft k k e).comp a) := by
  intro x
  rw [LinearMap.comp_apply,u x]
  rfl

theorem split_project [Finite K] (π : (J → R) →ₗ[R] (K → R))
    (s : Function.Surjective (π.comp A)) (i : ∀ x, π (A x) = 0 → A x = 0) : Split A := by
  obtain ⟨g,hg⟩ := Module.projective_lifting_property (π.comp A) LinearMap.id s
  refine ⟨g.comp π,fun x => ?_⟩
  rw [← sub_eq_zero,← map_sub]
  apply i
  rw [map_sub,map_sub,sub_eq_zero]
  exact LinearMap.congr_fun hg (π (A x))
end Oka.Grauert.Perfect
