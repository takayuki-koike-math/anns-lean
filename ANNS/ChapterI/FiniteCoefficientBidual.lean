module

public import ANNS.ChapterI.FiniteCoefficientCurrents
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-! # The coefficient bidual is the original finite-rank coefficient space

The isomorphism is the canonical evaluation map v ↦ (ell ↦ ell v), not a
coordinate-swapping identification of E with E*. Rank zero is included.
-/

@[expose] public section
noncomputable section
open Function
open scoped BigOperators

namespace ANNS.FiniteCoefficientCurrents

theorem canonicalBidual_bijective (r : ℕ) :
    Bijective (NormedSpace.inclusionInDoubleDual ℂ (Fin r → ℂ)) := by
  constructor
  · intro v w h
    funext i
    exact congrArg (fun ℓ : StrongDual ℂ (StrongDual ℂ (Fin r → ℂ)) ↦ ℓ (ContinuousLinearMap.proj i)) h
  · intro Φ
    let v : Fin r → ℂ := fun i ↦ Φ (ContinuousLinearMap.proj i)
    refine ⟨v,?_⟩
    apply ContinuousLinearMap.ext
    intro ℓ
    change ℓ v=Φ ℓ
    have he := functional_dualCoordinates r ℓ
    have hv := congrArg (fun L : StrongDual ℂ (Fin r → ℂ) ↦ L v) he
    rw [functional_apply] at hv
    calc
      ℓ v=∑ i : Fin r,dualCoordinates r ℓ i*v i := hv.symm
      _=Φ (functional r (dualCoordinates r ℓ)) := by
        simp only [functional,map_sum,map_smul,smul_eq_mul]
        rfl
      _=Φ ℓ := congrArg Φ he

def canonicalBidualEquiv (r : ℕ) : (Fin r → ℂ) ≃ₗ[ℂ] StrongDual ℂ (StrongDual ℂ (Fin r → ℂ)) :=
  LinearEquiv.ofBijective (NormedSpace.inclusionInDoubleDual ℂ (Fin r → ℂ)).toLinearMap
    (canonicalBidual_bijective r)

theorem canonicalBidualEquiv_apply (r : ℕ) (v : Fin r → ℂ) (ℓ : StrongDual ℂ (Fin r → ℂ)) :
    canonicalBidualEquiv r v ℓ=ℓ v := rfl

theorem canonicalBidualEquiv_symm_apply (r : ℕ) (Φ : StrongDual ℂ (StrongDual ℂ (Fin r → ℂ)))
    (i : Fin r) : (canonicalBidualEquiv r).symm Φ i=Φ (ContinuousLinearMap.proj i) := by
  have h := (canonicalBidualEquiv r).apply_symm_apply Φ
  exact congrArg (fun L : StrongDual ℂ (StrongDual ℂ (Fin r → ℂ)) ↦ L (ContinuousLinearMap.proj i)) h

end ANNS.FiniteCoefficientCurrents
