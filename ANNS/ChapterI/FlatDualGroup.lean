module

public import ANNS.ChapterI.FlatDualCoefficients

/-! # A discrete structure group for the actual contragredient action

Local constancy of the original cocycle makes the discrete topology sufficient.
No continuity of inversion in the original structure group is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.FlatDualCoefficients

def DualGroup (G : Type*) (_r : ℕ) := G

instance {G : Type*} {r : ℕ} [Group G] : Group (DualGroup G r) := inferInstanceAs (Group G)
instance {G : Type*} {r : ℕ} : TopologicalSpace (DualGroup G r) := ⊥
instance {G : Type*} {r : ℕ} : DiscreteTopology (DualGroup G r) := ⟨rfl⟩

def dualGroupMap (G : Type*) (r : ℕ) [Group G] : G →* DualGroup G r where
  toFun g := g
  map_one' := rfl
  map_mul' _ _ := rfl

variable {G : Type*} [Group G] [TopologicalSpace G] (r : ℕ)
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]

instance dualGroupAction : DistribMulAction (DualGroup G r) (Fin r → ℂ) where
  smul g z := action r (G := G) (show G from g) z
  one_smul := action_one_apply r (G := G)
  mul_smul g h z := action_mul_apply r (G := G) g h z
  smul_zero g := (action r (G := G) (show G from g)).map_zero
  smul_add g := (action r (G := G) (show G from g)).map_add

instance dualGroupScalarComm : SMulCommClass (DualGroup G r) ℂ (Fin r → ℂ) where
  smul_comm g z v := (action r (G := G) (show G from g)).map_smul z v

instance dualGroupContinuousAction : ContinuousSMul (DualGroup G r) (Fin r → ℂ) where
  continuous_smul := continuous_prod_of_discrete_left.mpr
    (fun g ↦ (action r (G := G) (show G from g)).continuous)

theorem dualGroup_functional (g : G) (z v : Fin r → ℂ) :
    (coordinates r).symm (dualGroupMap G r g • z) v=(coordinates r).symm z (g⁻¹ • v) :=
  action_functional r (G := G) g z v

theorem dualGroup_coordinate (g : G) (ℓ : StrongDual ℂ (Fin r → ℂ)) (i : Fin r) :
    (dualGroupMap G r g • coordinates r ℓ) i=ℓ (g⁻¹ • Pi.single i 1) := by
  have he (z : Fin r → ℂ) : (coordinates r).symm z (Pi.single i 1)=z i :=
    congrArg (fun w ↦ w i) ((coordinates r).apply_symm_apply z)
  have h := dualGroup_functional r g (coordinates r ℓ) (Pi.single i 1)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact (he _).symm.trans h

end ANNS.FlatDualCoefficients
