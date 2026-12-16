module

public import ANNS.ChapterII.FreeGermsLocal
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # ANNS II.3.103, Stacks 01C6. Restriction and tensor products of arbitrary local bases. -/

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


open RankDescent
variable {K : Type u}

def restrict (p : FrameGerms.Data M U I) (k : V ≤ U) : FrameGerms.Data M V I where
  v i := resM k (p.v i)
  atPoint y hy := p.atPoint y (k hy)
  agree y hy i := (p.agree y (k hy) i).trans (germ_res k _ hy).symm

def tensor (p : FrameGerms.Data M U I) (q : FrameGerms.Data N U K) :
    FrameGerms.Data ((Modules.tensor N).obj M) U (I × K) where
  v i := pureTensor (p.v i.1) (q.v i.2)
  atPoint y hy :=
    ((p.atPoint y hy).tensorProduct (q.atPoint y hy)).map (tensorEquiv M N y).symm
  agree y hy i := by
    rw [Module.Basis.map_apply,Module.Basis.tensorProduct_apply',p.agree,q.agree,
      tensorEquiv_symm_pure]

def tensorBasis (e : M.over U ≅ localFree U I) (d : N.over V ≅ localFree V K) :
    ((Modules.tensor N).obj M).over (U ⊓ V) ≅ localFree (U ⊓ V) (I × K) :=
  localBasis (tensor (restrict (data e) inf_le_left) (restrict (data d) inf_le_right))

theorem tensor_generator (e : M.over U ≅ localFree U I) (d : N.over V ≅ localFree V K)
    (h : T ≤ U ⊓ V) (i : I) (j : K) :
    StalkBasis.generator (tensorBasis e d) h (i,j) =
      pureTensor (StalkBasis.generator e (h.trans inf_le_left) i)
        (StalkBasis.generator d (h.trans inf_le_right) j) := by
  rw [tensorBasis,generator]
  change resM h (pureTensor (resM inf_le_left (StalkBasis.generator e le_rfl i))
    (resM inf_le_right (StalkBasis.generator d le_rfl j))) = _
  rw [pureTensor_res,res_comp,res_comp,StalkBasis.generator_res e le_rfl (h.trans inf_le_left),
    StalkBasis.generator_res d le_rfl (h.trans inf_le_right)]

theorem tensor_locallyFree (h : Modules.LocallyFree M) (k : Modules.LocallyFree N) :
    Modules.LocallyFree ((Modules.tensor N).obj M) := by
  apply locally_free_iff.mpr
  intro y
  obtain ⟨D,hd,I,⟨p⟩⟩ := locally_free_iff.mp h y
  obtain ⟨T,ht,K,⟨q⟩⟩ := locally_free_iff.mp k y
  exact ⟨D ⊓ T,⟨hd,ht⟩,I × K,⟨tensor (restrict p inf_le_left) (restrict q inf_le_right)⟩⟩

end ANNS.ChapterII.Ringed.FreeGerms
