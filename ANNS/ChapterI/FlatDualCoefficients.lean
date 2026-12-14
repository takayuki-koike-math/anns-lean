module

public import ANNS.ChapterI.FlatNativeGlobalFrame
public import ANNS.ChapterI.FiniteCoefficientCurrents

/-! # The actual contragredient coefficient representation in standard coordinates

Coordinates of a functional are its values on the standard basis. Thus the
dual action is the transpose of the inverse original action, with no complex
conjugation. It remains valid in rank zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

namespace ANNS.FlatDualCoefficients
open CousinData.Cocycle

def coordinates (r : ℕ) : StrongDual ℂ (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
  (FiniteCoefficientCurrents.dualEquiv r).toContinuousLinearEquiv

theorem coordinates_apply (r : ℕ) (ℓ : StrongDual ℂ (Fin r → ℂ)) (i : Fin r) :
    coordinates r ℓ i=ℓ (Pi.single i 1) := rfl

variable (r : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]

def action (g : G) : (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
  (coordinates r).symm.trans
    (((actionCLE (F := Fin r → ℂ) g).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)).trans (coordinates r))

theorem action_functional (g : G) (z v : Fin r → ℂ) :
    (coordinates r).symm (action r g z) v=(coordinates r).symm z (g⁻¹ • v) := by
  change (coordinates r).symm ((coordinates r)
    (((actionCLE (F := Fin r → ℂ) g).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ))
      ((coordinates r).symm z))) v=_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem action_one_apply (z : Fin r → ℂ) : action r (1 : G) z=z := by
  apply (coordinates r).symm.injective
  apply ContinuousLinearMap.ext
  intro v
  rw [action_functional,inv_one,one_smul]

theorem action_mul_apply (g h : G) (z : Fin r → ℂ) :
    action r (g*h) z=action r g (action r h z) := by
  apply (coordinates r).symm.injective
  apply ContinuousLinearMap.ext
  intro v
  rw [action_functional,action_functional,action_functional,mul_inv_rev,mul_smul]

def representation : G →* FlatLinearGroup.LinearGroup r where
  toFun g := (action r g).toUnit
  map_one' := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    exact action_one_apply r
  map_mul' g h := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    exact action_mul_apply r g h

theorem representation_apply (g : G) (z : Fin r → ℂ) :
    representation r g • z=action r g z := rfl

theorem representation_functional (g : G) (ℓ : StrongDual ℂ (Fin r → ℂ)) (v : Fin r → ℂ) :
    (coordinates r).symm (representation r g • coordinates r ℓ) v=ℓ (g⁻¹ • v) := by
  rw [representation_apply,action_functional,ContinuousLinearEquiv.symm_apply_apply]

end ANNS.FlatDualCoefficients
