module

public import ANNS.ChapterI.SchwartzResolvent
public import ANNS.ChapterI.FiniteFormModel

/-! # I.8.63. Recording all ordered coefficients with the factorial normalization. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.EuclideanGraph

open Filter Topology MeasureTheory TopologicalSpace ExteriorSymbol ExteriorDerivative
open scoped InnerProductSpace SchwartzMap Laplacian Distributions ContDiff Classical ComplexConjugate
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  [MeasurableSpace E] [BorelSpace E] (p : ℕ)
local notation:max "Alt " p:arg => (E [⋀^Fin p]→L[ℝ] ℂ)
local notation:max "Test " p:arg => (Tests E ℂ p ⊤)
local notation:max "Coef " p:arg => (EuclideanSpace ℂ (Fin p → ι))

def weight (p : ℕ) : ℂ := (Real.sqrt (p.factorial:ℝ))⁻¹

theorem weight_sq : weight p*conj (weight p)=(p.factorial:ℂ)⁻¹ := by
  simp only [weight,map_inv₀,Complex.conj_ofReal,← mul_inv]
  congr 1
  exact_mod_cast Real.mul_self_sqrt (show 0 ≤ (p.factorial:ℝ) by positivity)

def encode (b : OrthonormalBasis ι ℝ E) (p : ℕ) : Alt p →L[ℂ] Coef p := by
  let : FiniteDimensional ℂ (Alt p) := ExteriorPairing.finiteDimensional_form
  exact LinearMap.toContinuousLinearMap {
    toFun := fun a ↦ WithLp.toLp 2 (fun t : Fin p → ι ↦ weight p*a (b ∘ t))
    map_add' := by
      intro a c
      ext1 t
      change weight p*((a+c) (b ∘ t))=weight p*(a (b ∘ t))+weight p*(c (b ∘ t))
      rw [ContinuousAlternatingMap.add_apply,mul_add]
    map_smul' := by
      intro z a
      ext1 t
      change weight p*((z • a) (b ∘ t))=z*(weight p*(a (b ∘ t)))
      rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul,mul_left_comm] }

omit [MeasurableSpace E] [BorelSpace E] in
theorem encode_inner (a c : Alt p) :
    ⟪encode b p a,encode b p c⟫_ℂ=coefficientPair b.toBasis p c a := by
  rw [PiLp.inner_apply,coefficientPair,rawPair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [RCLike.inner_apply]
  change weight p*c (b ∘ t)*conj (weight p*a (b ∘ t))=(p.factorial:ℂ)⁻¹*_
  rw [map_mul,← weight_sq]
  change _=weight p*conj (weight p)*(c (b ∘ t)*conj (a (b ∘ t)))
  ring

end ANNS.EuclideanGraph
