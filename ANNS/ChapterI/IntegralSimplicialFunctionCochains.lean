module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import ANNS.ChapterI.IntegralNonnegativeCohomologyMaps

/-! # Actual simplicial cochains as functions on simplices

This convenient complex has the literal alternating-face coboundary.
Its later comparison with integral-chain duals uses the actual coproduct
generators, so no replacement of ordinary singular cohomology is implicit.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators

namespace ANNS.Integral.SimplicialCochains

universe u v
variable (X : SSet.{u}) (F : Type v) [AddCommGroup F]

abbrev Cochain (n : ℕ) := X _⦋n⦌ → F

def cosimplicial : CosimplicialObject (ModuleCat.{max u v} ℤ) where
  obj n := ModuleCat.of ℤ (Cochain X F n.len)
  map f := ModuleCat.ofHom
    { toFun c := fun s ↦ c (X.map f.op s)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id n := by
    apply ModuleCat.hom_ext
    ext c s
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext c s
    simp

def differential (n : ℕ) : Cochain X F n →ₗ[ℤ] Cochain X F (n+1) :=
  (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial X F) n).hom

theorem differential_apply (n : ℕ) (c : Cochain X F n) (s : X _⦋n+1⦌) :
    differential X F n c s=∑ i : Fin (n+2),(-1 : ℤ)^i.val • c (X.δ i s) := by
  simp [differential,_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    cosimplicial,CosimplicialObject.δ,SimplicialObject.δ]

theorem differential_square (n : ℕ) (c : Cochain X F n) :
    differential X F (n+1) (differential X F n c)=0 :=
  LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicial X F) n)) c

abbrev Cohomology (n : ℕ) :=
  NonnegativeCohomology.Cohomology (differential X F) (differential_square X F) n

variable {X} {Y : SSet.{u}}

def pullback (f : X ⟶ Y) (n : ℕ) : Cochain Y F n →ₗ[ℤ] Cochain X F n where
  toFun c s := c (f.app _ s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullback_differential (f : X ⟶ Y) (n : ℕ) (c : Cochain Y F n) :
    pullback F f (n+1) (differential Y F n c)=differential X F n (pullback F f n c) := by
  funext s
  change differential Y F n c (f.app _ s)=_
  rw [differential_apply,differential_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change c (Y.map (SimplexCategory.δ i).op (f.app _ s))=
    c (f.app _ (X.map (SimplexCategory.δ i).op s))
  exact congrArg c (congrArg (fun k ↦ k s) (f.naturality (SimplexCategory.δ i).op)).symm

def cohomologyPullback (f : X ⟶ Y) (n : ℕ) : Cohomology Y F n →ₗ[ℤ] Cohomology X F n :=
  NonnegativeCohomology.cohomologyMap (differential Y F) (differential_square Y F)
    (differential X F) (differential_square X F) (pullback F f)
    (pullback_differential F f) n

end ANNS.Integral.SimplicialCochains
