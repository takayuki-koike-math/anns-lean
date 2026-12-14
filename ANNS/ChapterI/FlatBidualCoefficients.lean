module

public import ANNS.ChapterI.FlatDualGroup

/-! # Canonical evaluation and the contragredient coefficient action -/

@[expose] public section
noncomputable section

namespace ANNS.FlatDualCoefficients

theorem coordinates_pairing_comm (r : ℕ) (v z : Fin r → ℂ) :
    (coordinates r).symm v z=(coordinates r).symm z v := by
  change FiniteCoefficientCurrents.functional r v z=FiniteCoefficientCurrents.functional r z v
  rw [FiniteCoefficientCurrents.functional_apply,FiniteCoefficientCurrents.functional_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem coordinates_pairing_evaluation (r : ℕ) (v : Fin r → ℂ) (ℓ : StrongDual ℂ (Fin r → ℂ)) :
    (coordinates r).symm v (coordinates r ℓ)=ℓ v := by
  rw [coordinates_pairing_comm,ContinuousLinearEquiv.symm_apply_apply]

variable {G : Type*} [Group G] [TopologicalSpace G] (r : ℕ)
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]

theorem contragredient_pairing (g : G) (v z : Fin r → ℂ) :
    (coordinates r).symm v (dualGroupMap G r g • z)=(coordinates r).symm (g⁻¹ • v) z :=
  (coordinates_pairing_comm r v _).trans
    ((dualGroup_functional r g z v).trans (coordinates_pairing_comm r z _))

end ANNS.FlatDualCoefficients
