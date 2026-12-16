module

public import ANNS.ChapterII.PointFiberQuotient
public import ANNS.ChapterII.PointFiberGlobal

/-! # ANNS II.3.98, II.3.107, II.3.110. A point with a surjective map on scalars sees the module modulo the kernel. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates PullbackStalk
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (x : X) {U : Opens Y} {V : Opens X}

variable [Subsingleton X] (M : Modules.Mod Y)

def tensorPoint : base f x M ≃+ sec ((inverse f).obj M) ⊤ :=
  letI := algebra f x
  (linearEquiv f x M).toAddEquiv.trans (globalGerm x _).symm

theorem tensorPoint_germ (z : base f x M) :
    globalGerm x _ (tensorPoint f x M z) = linearEquiv f x M z :=
  (globalGerm x _).apply_symm_apply _

abbrev reduction (I : Ideal (Y.presheaf.stalk (atBase f x))) :=
  (stalk M (atBase f x)) ⧸ (I • (⊤ : Submodule (Y.presheaf.stalk (atBase f x)) (stalk M (atBase f x))))

variable (I : Ideal (Y.presheaf.stalk (atBase f x))) (hs : Function.Surjective (PullbackStalk.sharp f x))
  (hk : RingHom.ker (PullbackStalk.sharp f x) = I)

def quotientEquiv : reduction f x M I ≃+ sec ((inverse f).obj M) ⊤ :=
  letI := algebra f x
  (baseEquiv (B := X.presheaf.stalk x) I hs hk (stalk M (atBase f x))).toAddEquiv.trans
    (tensorPoint f x M)

theorem quotientEquiv_mk (z : stalk M (atBase f x)) :
    globalGerm x _ (quotientEquiv f x M I hs hk (Submodule.Quotient.mk z)) =
      linearEquiv f x M (pure f x M 1 z) := by
  let := algebra f x
  change globalGerm x _ (tensorPoint f x M (baseEquiv (B := X.presheaf.stalk x) I hs hk
    (stalk M (atBase f x)) (Submodule.Quotient.mk z))) = _
  rw [tensorPoint_germ,baseEquiv_one]
  rfl

theorem quotientEquiv_germ (hu : atBase f x ∈ U) (z : sec M U)
    (k : (⊤ : Opens X) ≤ preimage f U) :
    quotientEquiv f x M I hs hk (Submodule.Quotient.mk (germ M hu z)) =
      resM k (pullSection f M U z) := by
  apply (globalGerm x _).injective
  rw [quotientEquiv_mk,one_germ,globalGerm_restrict x _ (show x ∈ preimage f U from hu) _ k]

theorem quotientEquiv_natural {N : Modules.Mod Y} (g : M ⟶ N) (z : stalk M (atBase f x)) :
    quotientEquiv f x N I hs hk (Submodule.Quotient.mk (TensorStalk.pointMap (atBase f x) g z)) =
      ((inverse f).map g).val.app (op ⊤) (quotientEquiv f x M I hs hk (Submodule.Quotient.mk z)) := by
  apply (globalGerm x _).injective
  rw [quotientEquiv_mk,globalGerm_map,quotientEquiv_mk,pure_natural]

end ANNS.ChapterII.Ringed.PointFiber
