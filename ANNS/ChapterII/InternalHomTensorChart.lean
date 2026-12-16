module

public import ANNS.ChapterII.InternalHomRead
public import ANNS.ChapterII.InternalHomPairing
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # ANNS II.3.103, II.3.108. On every trivializing open, compute the dual pairing using the tensor product with a finite power of the ring. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

open scoped TensorProduct
open MonoidalCategory

namespace Chart
variable {I : Type u} (e : Chart M U I) [Fintype I] (h : V ≤ U)
open scoped Classical

def dualChart : Chart (dual M) U I where
  coord k := e.read k (scalars X)
  res k l f i := e.read_res k l f i

def readScalar : sections M (scalars X) V ≃ₗ[R X V] (I → R X V) :=
  e.read h (scalars X)

def tensorChart (N : Modules.Mod X) :
    sec N V ⊗[R X V] sections M (scalars X) V ≃ₗ[R X V] sections M N V :=
  (TensorProduct.congr (LinearEquiv.refl (R X V) (sec N V)) (e.readScalar h)).trans
    ((TensorProduct.piScalarRight (R X V) (R X V) (sec N V) I).trans (e.read h N).symm)

theorem pairing_eq (N : Modules.Mod X) :
    onTensor M N V = (e.tensorChart h N).toLinearMap := by
  apply TensorProduct.ext'
  intro s f
  apply (e.read h N).injective
  rw [onTensor_tmul,LinearEquiv.coe_coe,tensorChart,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,TensorProduct.congr_tmul,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
  funext j
  rw [read_apply,rankOne_apply,Framing.resM_id]
  rfl

include e h in
theorem pairing_bijective (N : Modules.Mod X) :
    Function.Bijective (onTensor M N V) := by
  rw [e.pairing_eq h N]
  exact (e.tensorChart h N).bijective

end Chart

theorem dual_framed (h : IsFramed M) : IsFramed (dual M) := by
  intro x
  obtain ⟨V,hx,I,hI,⟨e⟩⟩ := h x
  let := Fintype.ofFinite I
  exact ⟨V,hx,I,hI,⟨e.dualChart⟩⟩

end ANNS.ChapterII.Ringed.InternalHom
