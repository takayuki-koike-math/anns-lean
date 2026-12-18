module

public import Oka.HyperFreeMiddle
public import Oka.HyperFiltrationSize
public import Oka.HyperFiltrationEdges

/-! Finite filtration by vector bundles over an arbitrary analytic base, including rank additivity and exactness after pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open AnalyticSpace BaseChange Tensor BundleMap ComplexStalk StalkModule LocalRank
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {Y : AnalyticSpace} {S : ShortComplex (SheafOfModules.{0} Y.R)}
open ResidueRank
variable {M : SheafOfModules.{0} Y.R} {l n : ℤ}
variable {E : E₂CohomologicalSpectralSequence (SheafOfModules.{0} Y.R)}
variable (c : Convergence E l n M) (h : ∀ q, FiniteLocallyFree (Y := Y) (c.gr q))

theorem rank_empty (t : IsZero M) (y : Y) : fibreRank M y = 0 :=
  (LocalRank.size_zero Y.T Y.scalars M y Y.atlas (RingHom.ext Y.reduce_constant)
    (free_zero (Y := Y) t).coherent.1).mpr (by rw [Leray.zero_support.mp t]; simp)

include h

theorem filtration_free (q : ℤ) : FiniteLocallyFree (Y := Y) (c.obj q) := by
  induction q using Int.inductionOn' (b := l) with
  | zero => exact free_zero (c.zero _ le_rfl)
  | succ q _ ih => exact free_middle (c.exact q) ih (h q)
  | pred q v _ => exact free_zero (c.zero _ (by omega))

theorem abutment_free : FiniteLocallyFree (Y := Y) M :=
  (filtration_free c h _).of_iso c.terminal

theorem filtration_rank (k : ℤ) (y : Y) :
    fibreRank (c.obj k) y = ∑ q ∈ Finset.Ico l k, fibreRank (c.gr q) y := by
  induction k using Int.inductionOn' (b := l) with
  | zero => rw [rank_empty (Y := Y) (c.zero l le_rfl),Finset.Ico_self,Finset.sum_empty]
  | succ k v ih =>
    have g : fibreRank (c.obj (k+1)) y = fibreRank (c.obj k) y + fibreRank (c.gr k) y :=
      rank_middle (c.exact k) (filtration_free c h k) (h k) y
    rw [g,ih,Numeric.sum_step _ v]
  | pred k v _ =>
    rw [rank_empty (Y := Y) (c.zero _ (by omega)),Finset.Ico_eq_empty_of_le (by omega),Finset.sum_empty]

theorem abutment_rank (y : Y) :
    fibreRank M y = ∑ q ∈ Finset.Icc l n, fibreRank (c.gr q) y := by
  have e : Finset.Ico l (n+1) = Finset.Icc l n := by
    ext; simp only [Finset.mem_Ico,Finset.mem_Icc]; omega
  exact (ResidueRank.size_iso (Y := Y) c.terminal y).symm.trans
    ((filtration_rank c h _ y).trans (by rw [e]))

theorem filtration_pull {D : AnalyticSpace} (i : D ⟶ Y) (q : ℤ) :
    ((ShortComplex.mk _ _ (c.comp q)).map (pull i)).ShortExact :=
  pull_short i (c.exact q) (fun z => (h q).flat (i.base z))
end Oka.Grauert.AnalyticSpace.Cohomology
