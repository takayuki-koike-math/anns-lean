module

public import ANNS.ChapterII.FreeGermsMap

/-! # ANNS II.3.103, Stacks 01C6. A relation with finite support is zero if it vanishes on every stalk. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

variable (p : FrameGerms.Data M U I)

variable (V : Over U) (v : (localFree U I).val.obj (op V)) (s : Finset I)

theorem cut_sum :
    (cut U s).val.app (op V) v = ∑ i ∈ s, gen V i (coord V i v) := by
  let l : (localFree U I ⟶ localFree U I) →+ (localFree U I).val.obj (op V) :=
    { toFun := fun f ↦ f.val.app (op V) v
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change l (cut U s) = _
  rw [StalkBasis.cut_eq,map_sum]
  rfl

theorem expansion (h : (cut U s).val.app (op V) v = v) :
    combine p V v = ∑ i ∈ s, coord V i v • resM V.hom.le (p.v i) := by
  conv => lhs; rw [← h,cut_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ combine_gen p V i _

theorem germ_expansion (h : (cut U s).val.app (op V) v = v) (hx : x ∈ V.left) :
    germ M hx (combine p V v) =
      ∑ i ∈ s, germR hx (coord V i v) • p.atPoint x (V.hom.le hx) i := by
  rw [expansion p V v s h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [p.agree,germ_smul,germ_res]

theorem coefficient (h : (cut U s).val.app (op V) v = v) (hx : x ∈ V.left) (i : I) (hi : i ∈ s) :
    (p.atPoint x (V.hom.le hx)).repr (germ M hx (combine p V v)) i =
      germR hx (coord V i v) := by
  rw [germ_expansion p V v s h hx]
  simp [map_sum,Module.Basis.repr_self,Finsupp.finsetSum_apply,Finsupp.single_apply,hi]

theorem kernel (h : (cut U s).val.app (op V) v = v) (hz : combine p V v = 0) : v = 0 := by
  refine h.symm.trans ((cut_sum V v s).trans (Finset.sum_eq_zero ?_))
  intro i hi
  have he : coord V i v = 0 := by
    apply TopCat.Presheaf.section_ext (X := X.carrier) X.sheaf V.left
    intro x hx
    change germR hx (coord V i v) = germR hx 0
    exact (coefficient p V v s h hx i hi).symm.trans
      (by rw [hz,map_zero,map_zero]; exact (map_zero (germR hx)).symm)
  rw [he,map_zero]

end ANNS.ChapterII.Ringed.FreeGerms
