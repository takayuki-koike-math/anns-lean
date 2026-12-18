module

public import ANNS.ChapterIII.NormalDerivative
public import ANNS.ChapterIII.NormalCoordinate

/-! # ANNS III.2.62. Multiplication by a coordinate shifts exactly one exponent of every coefficient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open Hardy
open scoped Weierstrass

variable {P Q : FormalMultilinearSeries ℂ (W ι) ℂ} {f g : W ι → ℂ} {j : ι}

open MvPolynomial

def bump (j : ι) (α : ι → ℕ) : ι → ℕ := Pi.single j 1 + α

theorem bump_sum (j : ι) (α : ι → ℕ) :
    ∑ i, bump j α i = (∑ i, α i) + 1 := by
  simp [bump,Finset.sum_add_distrib,Pi.single_apply,add_comm]

theorem bump_equiv (j : ι) (α : ι → ℕ) :
    Finsupp.equivFunOnFinite.symm (bump j α) =
      Finsupp.single j 1 + Finsupp.equivFunOnFinite.symm α := by
  ext i
  simp [bump,Pi.single_apply,Finsupp.single_apply,eq_comm]

omit [Fintype ι] in
theorem decr {α : ι → ℕ} (h : α j ≠ 0) : ∃ β, α = bump j β := by
  refine ⟨fun i ↦ α i - (Pi.single j 1 : ι → ℕ) i,funext fun i ↦ ?_⟩
  simp only [bump,Pi.add_apply]
  by_cases e : j = i
  · subst i
    rw [Pi.single_eq_same,add_tsub_cancel_of_le (Nat.one_le_iff_ne_zero.mpr h)]
  simp [Ne.symm e]

theorem mul_polynomial (hP : HasFPowerSeriesAt f P 0) (hQ : HasFPowerSeriesAt g Q 0)
    (he : ∀ᶠ x in 𝓝 (0 : W ι), f x = x j * g x) (k : ℕ) :
    finitePoly (indices ι (k+1)) (coefficients P) =
      X j * finitePoly (indices ι k) (coefficients Q) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_piece,map_mul,eval_X,eval_piece,shift_diag hP hQ he]
  rfl

theorem mul_coefficient (hP : HasFPowerSeriesAt f P 0) (hQ : HasFPowerSeriesAt g Q 0)
    (he : ∀ᶠ x in 𝓝 (0 : W ι), f x = x j * g x) (α : ι → ℕ) :
    coefficients P (bump j α) = coefficients Q α := by
  rw [← coeff_finitePoly _ (coefficients P) (mem_indices.mpr (bump_sum j α)),
    mul_polynomial hP hQ he,bump_equiv,coeff_X_mul,
    coeff_finitePoly _ _ (mem_indices.mpr rfl)]

end ANNS.ChapterIII.VanishingOrder
