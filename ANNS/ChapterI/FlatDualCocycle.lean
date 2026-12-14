module

public import ANNS.ChapterI.FlatDualGroup

/-! # The actual dual flat Cousin cocycle and its native fibers

The same cover, chosen indices, and contragredient transitions construct the
dual bundle. Flatness proves the required continuity without a separate
representation-continuity assumption on the original structure group.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle

namespace ANNS.CousinData.Cocycle

variable {ι X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι X G) (hc : c.IsFlat)

def dualLinearCocycle : Cocycle ι X (FlatDualCoefficients.DualGroup G r) where
  U := c.U
  isOpen_U := c.isOpen_U
  cover := c.cover
  transition i j x := FlatDualCoefficients.dualGroupMap G r (c.transition i j x)
  continuousOn_transition i j := continuousOn_iff_continuous_domRestrict.mpr
    (((hc i j).comp (FlatDualCoefficients.dualGroupMap G r)).continuous)
  cocycle i j k x hi hj hk := by
    rw [← map_mul,c.cocycle i j k x hi hj hk]

omit [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
  [ContinuousSMul G (Fin r → ℂ)] in
theorem dualLinearCocycle_flat : (c.dualLinearCocycle (r := r) hc).IsFlat :=
  fun i j ↦ (hc i j).comp (FlatDualCoefficients.dualGroupMap G r)

omit [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
  [ContinuousSMul G (Fin r → ℂ)] in
theorem dualLinearCocycle_transition (i j : ι) (x : X) :
    (c.dualLinearCocycle (r := r) hc).transition i j x=
      FlatDualCoefficients.dualGroupMap G r (c.transition i j x) := rfl

def dualNativeFiberEquiv (x : X) :
    (c.NativeFiber (F := Fin r → ℂ) hc x →L[ℂ] ℂ) ≃L[ℂ]
      ((c.dualLinearCocycle (r := r) hc).NativeFiber (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc) x) :=
  FlatDualCoefficients.coordinates r

theorem dualNativeFiberEquiv_apply (x : X) (ℓ : c.NativeFiber (F := Fin r → ℂ) hc x →L[ℂ] ℂ)
    (i : Fin r) : c.dualNativeFiberEquiv hc x ℓ i=ℓ (Pi.single i 1) := rfl

theorem dualNativeFiberEquiv_inverse_pairing (x : X)
    (z : (c.dualLinearCocycle (r := r) hc).NativeFiber (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc) x)
    (v : c.NativeFiber (F := Fin r → ℂ) hc x) :
    (c.dualNativeFiberEquiv hc x).symm z v=∑ i,z i*v i :=
  FiniteCoefficientCurrents.functional_apply r z v

end ANNS.CousinData.Cocycle
