module

public import Oka.HyperFreeFiltration

/-! Local freeness and rank on a protected diagonal without a global degeneration assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 114000
open AnalyticSpace BaseChange Tensor BundleMap ComplexStalk StalkModule LocalRank
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {Y : AnalyticSpace} {S : ShortComplex (SheafOfModules.{0} Y.R)}
open ResidueRank
variable {M : SheafOfModules.{0} Y.R} {l n : ℤ}
variable {E : E₂CohomologicalSpectralSequence (SheafOfModules.{0} Y.R)}
variable (c : Convergence E l n M)
open Hyper.Pages
variable (t : ∀ q, FiniteLocallyFree (Y := Y) ((E.page 2 le_rfl).X (n-q,q)))
  (s : ∀ q, StopsAt E 2 (n-q) q)

include c t s

theorem graded_free (q : ℤ) : FiniteLocallyFree (Y := Y) (c.gr q) :=
  (t q).of_iso (graded q c le_rfl (s q))

theorem diagonal_free : FiniteLocallyFree (Y := Y) M :=
  abutment_free c (graded_free c t s)

theorem diagonal_rank (y : Y) :
    fibreRank M y = ∑ q ∈ Finset.Icc l n, fibreRank ((E.page 2 le_rfl).X (n-q,q)) y := by
  rw [abutment_rank c (graded_free c t s)]
  exact Finset.sum_congr rfl (fun q _ =>
    (ResidueRank.size_iso (Y := Y) (graded q c le_rfl (s q)) y).symm)

theorem diagonal_exact {D : AnalyticSpace} (i : D ⟶ Y) (q : ℤ) :
    ((ShortComplex.mk _ _ (c.comp q)).map (pull i)).ShortExact :=
  filtration_pull c (graded_free c t s) i q
end Oka.Grauert.AnalyticSpace.Cohomology
