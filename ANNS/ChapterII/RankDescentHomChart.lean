module

public import ANNS.ChapterII.RankDescentDual
public import ANNS.ChapterII.InternalHomTensorIso

/-! # ANNS II.3.103. Canonical rectangular coordinates on the sheaf Hom over each common open. -/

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

open InternalHom (homSheaf atOpen)

namespace Triv
variable (e : Triv M U r) (f : Triv N V s)

def entries (r : ℕ) (k : T ≤ V) :
    (ULift.{u} (Fin r) → sec N T) ≃ₗ[R X T] (Fin (r*s) → R X T) where
  toFun a i := f.coord k (a (ULift.up (finProdFinEquiv.symm i).1)) (finProdFinEquiv.symm i).2
  invFun b j := (f.coord k).symm (fun l ↦ b (finProdFinEquiv (j.down,l)))
  left_inv a := by
    funext i
    apply (f.coord k).injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    simp
  right_inv b := by
    funext i
    simp only [LinearEquiv.apply_symm_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  map_add' a b := by funext i; simp
  map_smul' a b := by funext i; simp

def hom : Triv (homSheaf M N) (U ⊓ V) (r*s) where
  coord h := (e.toChart.read (h.trans inf_le_left) N).trans (f.entries r (h.trans inf_le_right))
  res h k a i := by
    change f.coord (k.trans (h.trans inf_le_right))
      (e.toChart.read (k.trans (h.trans inf_le_left)) N (InternalHom.restrict k a)
        (ULift.up (finProdFinEquiv.symm i).1)) (finProdFinEquiv.symm i).2 = _
    rw [InternalHom.Chart.read_res,f.res (h.trans inf_le_right) k]
    rfl

theorem hom_coord (h : T ≤ U) (k : T ≤ V) (a : sec (homSheaf M N) T) (i : Fin r) (j : Fin s) :
    (e.hom f).coord (le_inf h k) a (finProdFinEquiv (i,j)) =
      f.coord k (atOpen a le_rfl (e.basis h i)) j := by
  simp only [hom,LinearEquiv.trans_apply,entries,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
    Equiv.symm_apply_apply]
  rw [← e.basis_eq]
  rfl

def homMatrix (h : T ≤ U) (k : T ≤ V) (a : sec (homSheaf M N) T) : Rect r s T :=
  Matrix.of (fun j i ↦ (e.hom f).coord (le_inf h k) a (finProdFinEquiv (i,j)))

theorem homMatrix_apply (h : T ≤ U) (k : T ≤ V) (a : sec (homSheaf M N) T) (v : sec M T) :
    e.homMatrix f h k a *ᵥ (e.coord h v) = f.coord k (atOpen a le_rfl v) := by
  have he := congrArg (fun z ↦ f.coord k (atOpen a le_rfl z)) (e.expansion h v)
  dsimp only at he
  rw [map_sum,map_sum] at he
  refine Eq.trans ?_ he
  funext j
  rw [Finset.sum_apply,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm (e.coord h v i)]
  exact congrArg (· * e.coord h v i) (e.hom_coord f h k a i j)

end Triv

end ANNS.ChapterII.Ringed.RankDescent
