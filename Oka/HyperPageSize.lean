module

public import Oka.HyperFiltrationSize
public import Oka.HyperDegenerate

/-! The numerical balance along a diagonal and the exact value once it is stable. -/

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
variable (E : E₂CohomologicalSpectralSequence D) (a n r : ℤ) (hr : 2 ≤ r)
open Pages

def diagonal : ℕ :=
  ∑ q ∈ Finset.Icc a n, size F ((E.page r hr).X (n-q,q))

def outRank : ℕ :=
  ∑ q ∈ Finset.Icc a n, rank F (outgoing E r hr (n-q) q)

def inRank : ℕ :=
  ∑ q ∈ Finset.Icc a n, rank F (incoming E r hr (n-q) q)

variable (t : ∀ x, FiniteAt F ((E.page 2 le_rfl).X x))
include t

theorem page_balance (p q : ℤ) :
    size F ((E.page (r+1) (by omega)).X (p,q)) +
      rank F (incoming E r hr p q) + rank F (outgoing E r hr p q) =
        size F ((E.page r hr).X (p,q)) := by
  rw [size_iso F (nextHomology E r hr p q)]
  exact homology_size F (around E r hr p q) ((stable F).pages E t r hr _)

theorem diagonal_balance :
    diagonal F E a n (r+1) (by omega) + inRank F E a n r hr + outRank F E a n r hr =
      diagonal F E a n r hr := by
  unfold diagonal inRank outRank
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => page_balance F E r hr t _ _

variable {E a n} (c : Convergence E a n A)
include c

theorem stable_size (h : n-a+2 ≤ r) : diagonal F E a n r hr = size F A := by
  rw [total_size F c t]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp hq
  exact size_iso F (c.diagonal q l u r h)

theorem degenerate_size (h : Degenerates E 2) :
    diagonal F E a n 2 le_rfl = size F A := by
  rw [total_size F c t]
  exact Finset.sum_congr rfl fun q _ => size_iso F (graded₂ q c h)
end Oka.Grauert.Hyper.Numeric
