module

public import ANNS.ChapterII.BundleBaseChangeFibers

/-! # ANNS II.3.99, II.3.103, II.3.108. Recognize isomorphisms and epimorphisms without a choice of bases. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleBaseChange

open Modules Descent Descent.Frame Twist.LocalCoordinates BundleSections
open InternalHom (space)
open PullbackStalk (preimage pullSection)
open scoped Classical
attribute [local instance] PointFiber.fiberModule
variable {S T : TopCat.{0}} {A : Functions S} {B : Functions T}
    (g : A.object ⟶ B.object) {U D : Opens T}
    {V : T → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {P : Regular B V} {Q : Regular A W}

open PointFiber (fiberMap evaluation pullbackLinear)
variable {g} (hp : Framed P) (hq : Framed Q)
  (a : (inverse (ringHom g)).obj P.sheaf ⟶ Q.sheaf)

set_option maxRecDepth 4096

theorem induced_formula (x : S) :
    ⇑(induced hp hq a x) = evaluation hq x ∘ fiberMap (S := A.object) x a ∘
      pullbackLinear g x P.sheaf ∘ (evaluation hp (base g x)).symm := by
  funext z
  simp only [induced,Function.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rfl

theorem fiber_formula (x : S) :
    ⇑(fiberMap (S := A.object) x a) = (evaluation hq x).symm ∘ induced hp hq a x ∘
      (evaluation hp (base g x)) ∘ (pullbackLinear g x P.sheaf).symm := by
  rw [induced_formula]
  funext z
  simp only [Function.comp_apply]
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]

theorem iso_iff :
    IsIso a ↔ ∀ x : S, Function.Bijective (induced hp hq a x) := by
  rw [PointFiber.iso_iff (S := A.object) a (FramePullback.finite (ringHom g) hp.finite) hq.finite]
  constructor
  · intro h x
    rw [induced_formula]
    exact (evaluation hq x).bijective.comp ((h x).comp
      ((pullbackLinear g x P.sheaf).bijective.comp (evaluation hp (base g x)).symm.bijective))
  · intro h x
    rw [fiber_formula hp hq]
    exact (evaluation hq x).symm.bijective.comp ((h x).comp
      ((evaluation hp (base g x)).bijective.comp (pullbackLinear g x P.sheaf).symm.bijective))

theorem epi_iff :
    Epi a ↔ ∀ x : S, Function.Surjective (induced hp hq a x) := by
  rw [PointFiber.epi_iff (S := A.object) a hq.finite]
  constructor
  · intro h x
    rw [induced_formula]
    exact (evaluation hq x).surjective.comp ((h x).comp
      ((pullbackLinear g x P.sheaf).surjective.comp (evaluation hp (base g x)).symm.surjective))
  · intro h x
    rw [fiber_formula hp hq]
    exact (evaluation hq x).symm.surjective.comp ((h x).comp
      ((evaluation hp (base g x)).surjective.comp (pullbackLinear g x P.sheaf).symm.surjective))

end ANNS.ChapterII.Ringed.BundleBaseChange
