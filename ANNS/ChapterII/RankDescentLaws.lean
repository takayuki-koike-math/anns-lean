module

public import ANNS.ChapterII.RankDescentRectangular

/-! # ANNS II.3.103. Identities, composition, conjugation and invertible matrices. -/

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

namespace Triv
variable (e : Triv M U r) (f : Triv N V s) (g : Triv P W t)

theorem matrix_ext {a b : Rect r s T} (h : T ≤ U)
    (H : ∀ x, a *ᵥ e.coord h x = b *ᵥ e.coord h x) : a = b := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨x,hx⟩ := (e.coord h).surjective (Pi.single i 1)
  rw [← hx,H]

theorem matrix_id (h : T ≤ U) : e.matrix e (𝟙 M) h h = 1 := by
  apply e.matrix_ext h
  intro x
  rw [matrix_coord,one_mulVec]
  rfl

theorem matrix_comp (u : M ⟶ N) (v : N ⟶ P) (h : T ≤ U) (k : T ≤ V) (l : T ≤ W) :
    f.matrix g v k l * e.matrix f u h k = e.matrix g (u ≫ v) h l := by
  apply e.matrix_ext h
  intro x
  rw [← mulVec_mulVec,matrix_coord,matrix_coord,matrix_coord]
  rfl

theorem matrix_change {U' V' : Opens X} (e' : Triv M U' r) (f' : Triv N V' s)
    (u : M ⟶ N) (h : T ≤ U) (k : T ≤ V) (h' : T ≤ U') (k' : T ≤ V') :
    e.matrix f u h k * (e.change e' h h').val =
      (f.change f' k k').val * e'.matrix f' u h' k' := by
  apply e'.matrix_ext h'
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,e'.matrix_coord]
  change _ *ᵥ act (e.change e' h h') _ = act (f.change f' k k') _
  rw [change_coord,change_coord,matrix_coord]

variable (d : Triv N V r)

def isoMatrix (u : M ≅ N) (h : T ≤ U) (k : T ≤ V) : GLr r T where
  val := e.matrix d u.hom h k
  inv := d.matrix e u.inv k h
  val_inv := by rw [matrix_comp,Iso.inv_hom_id,matrix_id]
  inv_val := by rw [matrix_comp,Iso.hom_inv_id,matrix_id]

theorem isoMatrix_res (u : M ≅ N) (h : T ≤ U) (k : T ≤ V) (l : D ≤ T) :
    resGL l (e.isoMatrix d u h k) = e.isoMatrix d u (l.trans h) (l.trans k) :=
  Units.ext (matrix_res e d u.hom h k l)

end Triv

end ANNS.ChapterII.Ringed.RankDescent
