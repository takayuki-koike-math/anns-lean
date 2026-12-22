module

public import Oka.HyperRankBalance

/-! Dimensions of all stages and of the abutment as finite sums of dimensions of graded pieces. -/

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
variable {E : E₂CohomologicalSpectralSequence D} {a n : ℤ}
variable (c : Convergence E a n A) (t : ∀ x, FiniteAt F ((E.page 2 le_rfl).X x))

omit [Abelian D] [F.PreservesZeroMorphisms] [F.PreservesHomology] in
theorem sum_step {M : Type*} [AddCommMonoid M] (f : ℤ → M) {i j : ℤ} (l : i ≤ j) :
    ∑ q ∈ Finset.Ico i (j+1), f q = ∑ q ∈ Finset.Ico i j, f q + f j := by
  have e : Finset.Ico i (j+1) = insert j (Finset.Ico i j) := by
    ext
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  rw [e,Finset.sum_insert (by simp),add_comm]

include t

theorem stage_size (k : ℤ) :
    size F (c.obj k) = ∑ q ∈ Finset.Ico a k, size F (c.gr q) := by
  induction k using Int.inductionOn' (b := a) with
  | zero => rw [size_zero F (c.zero a le_rfl),Finset.Ico_self,Finset.sum_empty]
  | succ k l ih =>
    rw [sum_step _ l]
    have e : size F (c.obj (k+1)) = size F (c.obj k) + size F (c.gr k) :=
      short_size F _ (c.exact k) ((stable F).stages c t _)
    rw [e,ih]
  | pred k l _ =>
    rw [size_zero F (c.zero _ (by omega)),Finset.Ico_eq_empty_of_le (by omega),Finset.sum_empty]

theorem total_size :
    size F A = ∑ q ∈ Finset.Icc a n, size F (c.gr q) := by
  have e : Finset.Ico a (n+1) = Finset.Icc a n := by
    ext
    simp only [Finset.mem_Ico,Finset.mem_Icc]
    omega
  rw [← size_iso F c.terminal,stage_size F c t,e]
end Oka.Grauert.Hyper.Numeric

