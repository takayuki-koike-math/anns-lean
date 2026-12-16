module

public import ANNS.ChapterII.RankDescentDual
public import ANNS.ChapterII.InternalHomDualMap

/-! # ANNS II.3.103. Dual maps are represented by transposes, dual transition matrices by inverse transposes. -/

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

open InternalHom (dualMap dualMap_apply)

namespace Triv
variable (e : Triv M U r) (f : Triv N V s)

theorem matrix_basis (u : M ⟶ N) (h : T ≤ U) (k : T ≤ V) (i : Fin s) (j : Fin r) :
    e.matrix f u h k i j = f.coord k (u.val.app (op T) (e.basis h j)) i :=
  LinearMap.toMatrix'_apply _ i j

theorem matrix_dual (u : M ⟶ N) (h : T ≤ U) (k : T ≤ V) :
    f.dual.matrix e.dual (dualMap u) k h = (e.matrix f u h k)ᵀ := by
  ext i j
  rw [transpose_apply,matrix_basis,matrix_basis,e.dual_coord,dualMap_apply,f.evaluation k,
    basis,LinearEquiv.apply_symm_apply,single_dotProduct,one_mul]

variable (g : Triv M V r)

theorem change_eq (h : T ≤ U) (k : T ≤ V) :
    (e.change g h k).val = g.matrix e (𝟙 M) k h := by
  apply g.matrix_ext k
  intro a
  rw [matrix_coord]
  exact e.change_coord g h k a

theorem dual_change (h : T ≤ U) (k : T ≤ V) :
    (e.dual.change g.dual h k).val = (g.change e k h).valᵀ := by
  rw [change_eq,change_eq]
  have he : dualMap (𝟙 M) = 𝟙 _ := (InternalHom.dualFunctor X).map_id (op M)
  rw [← he,matrix_dual]

end Triv

theorem Frames.dual_transition (b : Frames M r) (i j : b.I) (h : T ≤ b.U i) (k : T ≤ b.U j) :
    (b.dual.transition.g i j h k).val = ((b.transition.g i j h k)⁻¹).valᵀ := by
  rw [Cocycle.g_inv,b.dual.transition_g,b.transition_g]
  exact Triv.dual_change _ _ _ _

end ANNS.ChapterII.Ringed.RankDescent
