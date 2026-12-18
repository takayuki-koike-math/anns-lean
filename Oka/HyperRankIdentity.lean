module

public import Oka.HyperRankTotal

/-! The difference between second-page and limit dimensions is the sum of two consecutive nonnegative ranks. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (F : D ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms] [F.PreservesHomology]
variable {A B : D}
variable (E : E₂CohomologicalSpectralSequence D) (a n : ℤ)
variable (l : Region E a) (t : ∀ x, FiniteAt F ((E.page 2 le_rfl).X x))
include l t

theorem accumulated (k : ℕ) :
    diagonal F E a n 2 le_rfl = diagonal F E a n (k+2) (le_add_of_nonneg_left (Int.natCast_nonneg k)) +
      through F E a (n-1) k + through F E a n k := by
  induction k with
  | zero => simp [through]
  | succ k ih =>
    have e := diagonal_balance F E a n (k+2) (by omega) t
    rw [shift_rank F E a n _ _ l] at e
    have v : diagonal F E a n ((↑(k+1 : ℕ) : ℤ)+2) (by omega) =
        diagonal F E a n (k+2+1) (by omega) := by congr 1
    rw [ih,through_step,through_step,v]
    omega

variable {E a n} (c : Convergence E a n A)
include c

theorem rank_identity :
    diagonal F E a n 2 le_rfl =
      size F A + outgoingSum F E a (n-1) + outgoingSum F E a n := by
  let k := (n-a).toNat
  have e := accumulated F E a n l t k
  rw [through_eq F E a _ l k (by omega),through_eq F E a _ l k (by omega),
    stable_size F (k+2) (by omega) t c (by omega)] at e
  exact e

theorem weak_bound : size F A ≤ diagonal F E a n 2 le_rfl := by
  rw [rank_identity F l t c]
  omega
end Oka.Grauert.Hyper.Numeric
