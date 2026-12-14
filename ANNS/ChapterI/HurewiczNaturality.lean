module

public import ANNS.ChapterI.HurewiczAbelianization

/-! # Naturality of the integral Hurewicz homomorphism
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.AlgebraicTopology.Hurewicz

variable {X : Type u} [TopologicalSpace X] {x y z : X}

open ModuleHomologyRepresentatives SimplicialChains _root_.AlgebraicTopology

theorem class_eq (p : Path x x) :
    (map x (loopClass p)).toAdd =
      ((K X).homologyπ 1).hom ((K X).cyclesMk (chain p) 0 (by simp) (loopCycle p).property) := by
  apply (homology X).injective
  rw [map_loop]
  exact (quotientIso_cyclesMk (K X) 2 1 0 (by simp) (by simp) _ (Iso.refl _)
    (chain p) (loopCycle p).property (loopCycle p) rfl).symm

variable {Y : Type u} [TopologicalSpace Y] (f : C(X,Y))

theorem path_push (p : Path x y) :
    pushforward (TopCat.toSSet.map (TopCat.ofHom f)) 1 (chain p) =
      chain (p.map f.continuous) := by
  rw [chain,chain,pushforward_generator]
  apply congrArg (generator (simplices Y))
  apply TopCat.toSSetObj₁Equiv.injective
  ext t
  change f (TopCat.toSSetObj₁Equiv (pathSimplex p) t) =
    TopCat.toSSetObj₁Equiv (pathSimplex (p.map f.continuous)) t
  rw [pathSimplex,pathSimplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

def homologyMap : IntegralSingularHomology X 1 ⟶ IntegralSingularHomology Y 1 :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)

/-- Natural in all pointed spaces, including those with more than one path component. -/
theorem naturality (a : Pi1 X x) :
    (homologyMap f).hom (map x a).toAdd = (map (f x) (induced f x a)).toAdd := by
  obtain ⟨p,rfl⟩ := loop_surjective x a
  rw [induced_loopClass,class_eq,class_eq]
  exact homologyMap_cyclesMk (K X) 1 0 (by simp) (K Y)
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ (ULift.{u} ℤ)))
    _ _ _ _ (path_push f p)

end ANNS.AlgebraicTopology.Hurewicz
