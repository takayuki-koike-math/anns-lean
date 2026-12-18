module

public import ANNS.ChapterIII.DiagonalOrder
public import ANNS.ChapterIII.IdealOrder
public import ANNS.ChapterIII.HartogsExpansion

/-! # ANNS III.2.61. All Taylor coefficients of degree below r vanish exactly for germs in m^r -/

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

open Hardy MvPolynomial
open scoped Weierstrass

variable {P : FormalMultilinearSeries ℂ (W ι) ℂ} {f : W ι → ℂ}

theorem eval_piece (P : FormalMultilinearSeries ℂ (W ι) ℂ) (k : ℕ) (x : ι → ℂ) :
    eval x (finitePoly (indices ι k) (coefficients P)) =
      P k (fun _ ↦ (EuclideanSpace.equiv ι ℂ).symm x) := by
  rw [eval_finitePoly,← block_coefficients]
  rfl

theorem piece_iff :
    (∀ v : W ι, P k (fun _ ↦ v) = 0) ↔
      ∀ α : ι → ℕ, ∑ i, α i = k → coefficients P α = 0 := by
  constructor
  · intro h α hα
    have he : finitePoly (indices ι k) (coefficients P) = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [eval_piece,h,map_zero]
    rw [← coeff_finitePoly (indices ι k) (coefficients P) (mem_indices.mpr hα),he]; simp
  intro h v
  rw [← block_coefficients]
  exact Finset.sum_eq_zero fun α hα ↦ by rw [h α (mem_indices.mp hα),zero_mul]

theorem mem_iff_coefficients (hP : HasFPowerSeriesAt f P 0) :
    ofFun f hP.analyticAt ∈ maximal (W ι) ^ k ↔
      ∀ α : ι → ℕ, ∑ i, α i < k → coefficients P α = 0 := by
  simp only [mem_iff_series hP,piece_iff]
  exact ⟨fun h α ha ↦ h _ ha α rfl,fun h _ hj α he ↦ h α (he.symm ▸ hj)⟩

def taylorOrder (c : (ι → ℕ) → ℂ) : ℕ∞ :=
  ⨅ (α : ι → ℕ) (_ : c α ≠ 0), ((∑ i, α i : ℕ) : ℕ∞)

theorem le_taylorOrder {c : (ι → ℕ) → ℂ} :
    (k : ℕ∞) ≤ taylorOrder c ↔ ∀ α : ι → ℕ, ∑ i, α i < k → c α = 0 := by
  simp only [taylorOrder,le_iInf_iff,Nat.cast_le]
  constructor
  · intro h α hlt
    by_contra hn
    exact not_le.mpr hlt (h α hn)
  exact fun h α hn ↦ le_of_not_gt fun hlt ↦ hn (h α hlt)

theorem taylorOrder_eq (hP : HasFPowerSeriesAt f P 0) :
    taylorOrder (coefficients P) = pointOrder (ofFun f hP.analyticAt) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [le_taylorOrder,le_pointOrder,Weierstrass.maximal_eq_ker]
  exact (mem_iff_coefficients hP).symm

theorem taylorOrder_min {c : (ι → ℕ) → ℂ} (h : taylorOrder c = k) :
    ∃ α : ι → ℕ, c α ≠ 0 ∧ (∑ i, α i) = k ∧ ∀ β, c β ≠ 0 → k ≤ ∑ i, β i := by
  have hl : ∀ β, c β ≠ 0 → k ≤ ∑ i, β i :=
    fun β hn ↦ le_of_not_gt fun hlt ↦ hn (le_taylorOrder.mp h.ge β hlt)
  have hn : ¬ ((k+1 : ℕ) : ℕ∞) ≤ taylorOrder c := by
    rw [h,Nat.cast_le]
    exact Nat.not_succ_le_self k
  rw [le_taylorOrder] at hn
  push Not at hn
  obtain ⟨α,hα,ha⟩ := hn
  exact ⟨α,ha,le_antisymm (Nat.le_of_lt_succ hα) (hl α ha),hl⟩

end ANNS.ChapterIII.VanishingOrder
