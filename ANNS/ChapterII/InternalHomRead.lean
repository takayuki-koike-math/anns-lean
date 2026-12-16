module

public import ANNS.ChapterII.InternalHomCharts

/-! # ANNS II.3.103, II.3.108. Images of a finite basis specify local homomorphisms uniquely. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

open Twist.LocalCoordinates
variable {I : Type u}

namespace Chart
variable (e : Chart M U I) [Fintype I] (h : V ≤ U)

def assembleAt (v : I → sec N V) (k : T ≤ V) : sec M T →ₗ[R X T] sec N T where
  toFun s := ∑ i, e.coord (k.trans h) s i • resM k (v i)
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,smul_smul]

def assemble (v : I → sec N V) : sections M N V := by
  refine ⟨fun j ↦ e.assembleAt h v j.property,?_⟩
  intro T D k l s
  change resM l (∑ i, e.coord (k.trans h) s i • resM k (v i)) =
    ∑ i, e.coord ((l.trans k).trans h) (resM l s) i • resM (l.trans k) (v i)
  have sum (t : I → sec N T) : resM l (∑ i, t i) = ∑ i, resM l (t i) :=
    map_sum (N.val.map (homOfLE l).op).hom _ _
  rw [sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [res_smul,res_comp,e.res (k.trans h) l]

theorem assemble_basis (v : I → sec N V) (i : I) :
    atOpen (e.assemble h v) (le_refl V) (e.basis h i) = v i := by
  classical
  change (∑ j, e.coord h (e.basis h i) j • resM (le_refl V) (v j)) = v i
  simp [e.coord_basis,Framing.resM_id]

theorem assemble_read (f : sections M N V) :
    e.assemble h (fun i ↦ atOpen f (le_refl V) (e.basis h i)) = f := by
  apply ext
  intro T k s
  change (∑ i, e.coord (k.trans h) s i • resM k
    (atOpen f (le_refl V) (e.basis h i))) = atOpen f k s
  have a := congrArg (atOpen f k) (e.expansion (k.trans h) s)
  rw [map_sum] at a
  refine Eq.trans ?_ a
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,natural,basis_res]

def read (N : Modules.Mod X) : sections M N V ≃ₗ[R X V] (I → sec N V) where
  toFun f i := atOpen f (le_refl V) (e.basis h i)
  invFun v := e.assemble h v
  left_inv := e.assemble_read h
  right_inv v := funext (e.assemble_basis h v)
  map_add' _ _ := rfl
  map_smul' r f := by
    funext i
    change resR (le_refl V) r • atOpen f (le_refl V) (e.basis h i) =
      r • atOpen f (le_refl V) (e.basis h i)
    rw [Atlas.idR]

theorem read_apply (f : sections M N V) (i : I) :
    e.read h N f i = atOpen f (le_refl V) (e.basis h i) := rfl

theorem read_res (k : T ≤ V) (f : sections M N V) (i : I) :
    e.read (k.trans h) N (restrict k f) i = resM k (e.read h N f i) := by
  rw [read_apply,read_apply,natural,basis_res]
  rfl

end Chart

end ANNS.ChapterII.Ringed.InternalHom
