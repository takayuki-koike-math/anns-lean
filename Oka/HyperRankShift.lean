module

public import Oka.HyperPageSize

/-! A differential contributes equally to consecutive diagonals. Zero terms outside the quadrant take care of the endpoints. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 142000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (F : D ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms]
variable {A B : D}
variable (E : E₂CohomologicalSpectralSequence D) (a n r : ℤ) (hr : 2 ≤ r)
open Pages

def Region : Prop :=
  ∀ i j : ℤ, i < 0 ∨ j < a → IsZero ((E.page 2 le_rfl).X (i,j))

theorem rank_of_zero {f : A ⟶ B} (h : f = 0) : rank F f = 0 :=
  zero_rank (by rw [h,F.map_zero])

omit [F.PreservesZeroMorphisms] in
theorem in_out (q : ℤ) :
    rank F (incoming E r hr (n-q) q) =
      rank F (outgoing E r hr (n-1-(q+r-1)) (q+r-1)) := by
  unfold Pages.incoming Pages.outgoing
  rw [show n-1-(q+r-1) = n-q-r by omega,sub_add_cancel,show q+r-1+1-r = q by omega]

variable (l : Region E a)
include l

theorem domain_mem (p q : ℤ) (v : rank F (outgoing E r hr p q) ≠ 0) :
    a ≤ q ∧ 0 ≤ p ∧ a ≤ q+1-r := by
  have h : ¬(p < 0 ∨ q < a) :=
    fun e => v (rank_of_zero F ((pages_zero E _ (l _ _ e) r hr).eq_of_src _ _))
  have k : ¬ (q+1-r < a) :=
    fun e => v (rank_of_zero F ((pages_zero E _ (l (p+r) _ (.inr e)) r hr).eq_of_tgt _ _))
  omega

theorem shift_rank : inRank F E a n r hr = outRank F E a (n-1) r hr := by
  unfold inRank outRank
  refine Finset.sum_bij_ne_zero (fun q _ _ => q+r-1) ?_ ?_ ?_ (fun q _ _ => in_out F E n r hr q)
  · intro q _ v
    rw [in_out] at v
    have g := domain_mem F E a r hr l _ _ v
    exact Finset.mem_Icc.mpr (by omega)
  · intro _ _ _ _ _ _ e
    omega
  · intro q _ v
    have g := domain_mem F E a r hr l _ _ v
    refine ⟨q+1-r, Finset.mem_Icc.mpr (by omega), ?_,by omega⟩
    rw [in_out,show q+1-r+r-1 = q by omega]
    exact v
end Oka.Grauert.Hyper.Numeric
