module

public import ANNS.ChapterII.RankDescentCocycle

/-! # ANNS II.3.103. Compatible tuples of vectors form a presheaf of modules. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

open Descent.Atlas (compR idR)

def resVec (l : D ≤ T) : (Fin r → R X T) →+ (Fin r → R X D) where
  toFun x := resR l ∘ x
  map_zero' := funext (fun _ ↦ map_zero (resR l))
  map_add' x y := funext (fun i ↦ map_add (resR l) (x i) (y i))

theorem resVec_apply (l : D ≤ T) (x : Fin r → R X T) (i : Fin r) :
    resVec l x i = resR l (x i) := rfl

theorem resVec_comp (l : D ≤ T) (k : T ≤ V) (x : Fin r → R X V) :
    resVec l (resVec k x) = resVec (l.trans k) x :=
  funext (fun i ↦ compR l k (x i))

theorem resVec_id (x : Fin r → R X T) : resVec le_rfl x = x :=
  funext (fun i ↦ idR (x i))

theorem resVec_act (l : D ≤ T) (g : GLr r T) (x : Fin r → R X T) :
    resVec l (act g x) = act (resGL l g) (resVec l x) := act_res _ _ _

theorem resVec_smul (l : D ≤ T) (a : R X T) (x : Fin r → R X T) :
    resVec l (a • x) = resR l a • resVec l x :=
  funext (fun i ↦ map_mul (resR l) a (x i))

namespace Cocycle
variable (A : Cocycle X r)

abbrev product (T : Opens X) := ∀ i, Fin r → R X (T ⊓ A.U i)

instance modProd (T : Opens X) : Module (R X T) (A.product T) :=
  letI (i : A.I) : Module (R X T) (Fin r → R X (T ⊓ A.U i)) :=
    Module.compHom (Fin r → R X (T ⊓ A.U i)) (resR (inf_le_left : T ⊓ A.U i ≤ T))
  inferInstanceAs (Module (R X T) (∀ i, Fin r → R X (T ⊓ A.U i)))

def tuples (T : Opens X) : Submodule (R X T) (A.product T) where
  carrier := {x | ∀ i j (D : Opens X) (h : D ≤ T) (hi : D ≤ A.U i) (hj : D ≤ A.U j),
    resVec (le_inf h hi) (x i) = act (A.g i j hi hj) (resVec (le_inf h hj) (x j))}
  zero_mem' := by
    intro i j D h hi hj
    change resVec (le_inf h hi) 0 = act (A.g i j hi hj) (resVec (le_inf h hj) 0)
    rw [map_zero,map_zero,map_zero]
  add_mem' := by
    intro x y hx hy i j D h hi hj
    rw [Pi.add_apply,Pi.add_apply,map_add,map_add,hx i j D h hi hj,hy i j D h hi hj,map_add]
  smul_mem' := by
    intro a x hx i j D h hi hj
    change resVec (le_inf h hi) (resR (inf_le_left : T ⊓ A.U i ≤ T) a • x i) =
      act _ (resVec (le_inf h hj) (resR (inf_le_left : T ⊓ A.U j ≤ T) a • x j))
    rw [resVec_smul,resVec_smul,Descent.Atlas.compR,Descent.Atlas.compR,
      hx i j D h hi hj,map_smul]

def restrict (h : D ≤ T) : A.tuples T →+ A.tuples D where
  toFun x := ⟨fun i ↦ resVec (inf_le_inf h (le_refl (A.U i))) (x.val i),by
    intro i j V k hi hj
    rw [resVec_comp,resVec_comp]
    exact x.property i j V (k.trans h) hi hj⟩
  map_zero' := Subtype.ext (funext fun i ↦ map_zero (resVec (inf_le_inf h (le_refl (A.U i)))))
  map_add' x y := Subtype.ext (funext fun i ↦
    map_add (resVec (inf_le_inf h (le_refl (A.U i)))) (x.val i) (y.val i))

theorem restrict_smul (h : D ≤ T) (a : R X T) (x : A.tuples T) :
    A.restrict h (a • x) = resR h a • A.restrict h x := by
  apply Subtype.ext
  funext i
  change resVec (inf_le_inf h (le_refl (A.U i))) (resR (inf_le_left : T ⊓ A.U i ≤ T) a • x.val i) =
    resR (inf_le_left : D ⊓ A.U i ≤ D) (resR h a) • resVec (inf_le_inf h (le_refl (A.U i))) (x.val i)
  rw [resVec_smul,compR,compR]

end Cocycle

end ANNS.ChapterII.Ringed.RankDescent
