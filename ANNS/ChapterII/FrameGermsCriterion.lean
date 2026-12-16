module

public import ANNS.ChapterII.StalkHomBasis

/-! # ANNS II.3.103. A proposed finite frame is detected by its germs at all points. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FrameGerms

open Modules Descent Descent.Frame Twist.LocalCoordinates
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D W : Opens X}
    {M N : Modules.Mod X} {x : X} {I : Type u} [Fintype I]

structure Data (M : Modules.Mod X) (U : Opens X) (I : Type u) where
  v : I → sec M U
  atPoint : ∀ x : X, x ∈ U → Module.Basis I (X.presheaf.stalk x) (stalk M x)
  agree : ∀ x (hx : x ∈ U) i, atPoint x hx i = germ M hx (v i)

def ofChart (e : InternalHom.Chart M U I) : Data M U I where
  v := e.basis le_rfl
  atPoint _ hu := StalkHom.germBasis e hu
  agree _ hu i := StalkHom.germBasis_apply e hu i

namespace Data
variable (p : Data M U I)

def combine (k : V ≤ U) : (I → R X V) →ₗ[R X V] sec M V where
  toFun a := ∑ i, a i • resM k (p.v i)
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [smul_smul,Finset.smul_sum]

theorem combine_res (k : V ≤ U) (l : T ≤ V) (a : I → R X V) :
    resM l (p.combine k a) = p.combine (l.trans k) (resR l ∘ a) := by
  have hs (z : I → sec M V) : resM l (∑ i, z i) = ∑ i, resM l (z i) :=
    map_sum (M.val.map (homOfLE l).op).hom _ _
  change resM l (∑ i, a i • resM k (p.v i)) = ∑ i, resR l (a i) • resM (l.trans k) (p.v i)
  simp only [hs,res_smul,res_comp]

theorem germ_combine (k : V ≤ U) (hv : x ∈ V) (a : I → R X V) :
    germ M hv (p.combine k a) = ∑ i, germR hv (a i) • p.atPoint x (k hv) i := by
  change germ M hv (∑ i, a i • resM k (p.v i)) = _
  simp only [map_sum,germ_smul,germ_res,p.agree]

theorem germ_coord (k : V ≤ U) (hv : x ∈ V) (a : I → R X V) (i : I) :
    (p.atPoint x (k hv)).repr (germ M hv (p.combine k a)) i = germR hv (a i) := by
  rw [p.germ_combine k hv]
  simp [map_sum,Module.Basis.repr_self,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem combine_injective (k : V ≤ U) : Function.Injective (p.combine k) := by
  intro a b he
  funext i
  apply TopCat.Presheaf.section_ext (X := X.carrier) X.sheaf V
  intro x hx
  exact (p.germ_coord k hx a i).symm.trans (by rw [he,p.germ_coord]; rfl)

end Data

end ANNS.ChapterII.Ringed.FrameGerms
