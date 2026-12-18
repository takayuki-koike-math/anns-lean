module

public import Oka.HyperOutgoingBound
public import Oka.HyperFiltrationSize

/-! A faithful finite-dimensional realization detects the vanishing of all higher differentials meeting one diagonal by equality in the weak bound. -/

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
variable {E : E₂CohomologicalSpectralSequence D} {a n : ℤ} (l : Region E a)
variable (t : ∀ x, FiniteAt F ((E.page 2 le_rfl).X x))
variable (c : Convergence E a n A)
open Pages

include t c

theorem size_stops (h : ∀ q, StopsAt E 2 (n-q) q) :
    size F A = diagonal F E a n 2 le_rfl :=
  (total_size F c t).trans (Finset.sum_congr rfl fun q _ =>
    size_iso F (graded q c le_rfl (h q)).symm)

include l

theorem size_eq_iff [F.Faithful] :
    size F A = diagonal F E a n 2 le_rfl ↔ ∀ q, StopsAt E 2 (n-q) q := by
  refine ⟨fun e q r hr _ => ?_,size_stops F t c⟩
  have b := rank_identity F l t c
  constructor
  · apply (rank_zero_iff F ((stable F).pages E t r hr (n-q-r,q+r-1))).mp
    exact Nat.eq_zero_of_le_zero ((incoming_le F E a n l q r hr).trans (by omega))
  · apply (rank_zero_iff F ((stable F).pages E t r hr (n-q,q))).mp
    exact Nat.eq_zero_of_le_zero ((outgoing_le F E a n l q r hr).trans (by omega))

omit c in
theorem degenerates_iff [F.Faithful] (T : ℤ → D) (b : ∀ i, Convergence E a i (T i)) :
    Degenerates E 2 ↔ ∀ i, size F (T i) = diagonal F E a i 2 le_rfl := by
  refine ⟨fun h i => size_stops F t (b i) (fun _ => h _ _),fun h i j => ?_⟩
  simpa only [add_sub_cancel_right] using (size_eq_iff F l t (b (i+j))).mp (h _) j
end Oka.Grauert.Hyper.Numeric
