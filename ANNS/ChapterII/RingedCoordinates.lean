module

public import ANNS.ChapterII.RingedClassification

/-! # II.3.104. Compatible tuples for an arbitrary multiplicative cocycle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Atlas
variable (A : Atlas X)

def g (i j : A.I) (h : T ≤ A.U i) (k : T ≤ A.U j) : R X T :=
  (unitSection X T (edge (units X).obj A.U A.a i j h k)).toMul.val

theorem g_mul (i j k : A.I) (hi : T ≤ A.U i) (hj : T ≤ A.U j) (hk : T ≤ A.U k) :
    A.g i j hi hj * A.g j k hj hk = A.g i k hi hk :=
  congrArg (fun z ↦ (unitSection X T z).toMul.val)
    (edge_add (units X).obj A.a A.closed i j k hi hj hk)

theorem g_id (i : A.I) (h : T ≤ A.U i) : A.g i i h h = 1 :=
  congrArg (fun z ↦ (unitSection X T z).toMul.val)
    (cocycle_edges (units X).obj A.U A.a A.closed i i i h h h).1

theorem g_res (i j : A.I) (h : T ≤ A.U i) (k : T ≤ A.U j) (l : D ≤ T) :
    resR l (A.g i j h k) = A.g i j (l.trans h) (l.trans k) :=
  congrArg (fun z ↦ (unitSection X D z).toMul.val)
    (edge_res (units X).obj A.a i j l h k)

theorem compR (h : D ≤ T) (k : T ≤ U) (a : R X U) :
    resR h (resR k a) = resR (h.trans k) a :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE k).op (homOfLE h).op) a).symm

theorem idR (a : R X T) : resR (le_refl T) a = a :=
  ConcreteCategory.congr_hom (X.presheaf.map_id _) a

abbrev product (T : Opens X) := ∀ i, R X (T ⊓ A.U i)

instance modProd (T : Opens X) : Module (R X T) (A.product T) :=
  letI (i : A.I) : Module (R X T) (R X (T ⊓ A.U i)) :=
    Module.compHom (R X (T ⊓ A.U i)) (resR (inf_le_left : T ⊓ A.U i ≤ T))
  inferInstanceAs (Module (R X T) (∀ i, R X (T ⊓ A.U i)))

def tuples (T : Opens X) : Submodule (R X T) (A.product T) where
  carrier := {x | ∀ i j (D : Opens X) (h : D ≤ T) (hi : D ≤ A.U i) (hj : D ≤ A.U j),
    resR (le_inf h hi) (x i) = A.g i j hi hj * resR (le_inf h hj) (x j)}
  zero_mem' := by
    intro i j D h hi hj
    change resR _ 0 = _ * resR _ 0
    rw [map_zero,map_zero,mul_zero]
  add_mem' := by
    intro x y hx hy i j D h hi hj
    rw [Pi.add_apply, Pi.add_apply,map_add,map_add,hx i j D h hi hj,hy i j D h hi hj,mul_add]
  smul_mem' := by
    intro r x hx i j D h hi hj
    change resR (le_inf h hi) (resR (inf_le_left : T ⊓ A.U i ≤ T) r * x i) =
      _ * resR (le_inf h hj) (resR (inf_le_left : T ⊓ A.U j ≤ T) r * x j)
    rw [map_mul,map_mul,compR,compR,hx i j D h hi hj,mul_left_comm]

def restrict (h : D ≤ T) : A.tuples T →+ A.tuples D where
  toFun x := ⟨fun i ↦ resR (inf_le_inf h (le_refl (A.U i))) (x.val i),by
    intro i j V k hi hj
    rw [compR,compR]
    exact x.property i j V (k.trans h) hi hj⟩
  map_zero' := Subtype.ext (funext fun i ↦ map_zero (resR (inf_le_inf h (le_refl (A.U i)))))
  map_add' x y := Subtype.ext (funext fun i ↦ map_add (resR (inf_le_inf h (le_refl (A.U i)))) (x.val i) (y.val i))

theorem restrict_smul (h : D ≤ T) (r : R X T) (x : A.tuples T) :
    A.restrict h (r • x) = resR h r • A.restrict h x := by
  apply Subtype.ext
  funext i
  change resR (inf_le_inf h (le_refl (A.U i))) (resR inf_le_left r * x.val i) =
    resR inf_le_left (resR h r) * resR (inf_le_inf h (le_refl (A.U i))) (x.val i)
  rw [map_mul,compR,compR]

end Atlas
end Descent
end ANNS.ChapterII.Ringed
