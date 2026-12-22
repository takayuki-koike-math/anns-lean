module

public import Oka.HyperRankShift

/-! Total outgoing ranks for one diagonal. Only finitely many pages contribute, even for an unbounded sequence. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (F : D ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms]
variable {A B : D}
variable (E : E₂CohomologicalSpectralSequence D) (a n r : ℤ) (hr : 2 ≤ r)
open Pages
variable (l : Region E a)

def through (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, outRank F E a n (i+2) (le_add_of_nonneg_left (Int.natCast_nonneg i))

def outgoingSum : ℕ := through F E a n (n-a).toNat

omit [F.PreservesZeroMorphisms] in
theorem through_step (k : ℕ) : through F E a n (k+1) =
    through F E a n k + outRank F E a n (k+2) (le_add_of_nonneg_left (Int.natCast_nonneg k)) := by
  unfold through
  rw [Finset.sum_range_succ]

include l

theorem out_zero (h : n-a+2 ≤ r) : outRank F E a n r hr = 0 := by
  refine Finset.sum_eq_zero fun q v => ?_
  have g := Finset.mem_Icc.mp v
  by_contra e
  have b := domain_mem F E a r hr l _ _ e
  omega

theorem through_eq (k : ℕ) (h : n-a ≤ k) :
    through F E a n k = outgoingSum F E a n := by
  have v : (n-a).toNat ≤ k := by omega
  clear h
  induction k, v using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [through_step,ih,out_zero F E a n _ _ l (by omega),add_zero]

theorem below (h : n ≤ a) : outgoingSum F E a n = 0 := by
  rw [← through_eq F E a n l 0 (by omega)]
  simp [through]
end Oka.Grauert.Hyper.Numeric
