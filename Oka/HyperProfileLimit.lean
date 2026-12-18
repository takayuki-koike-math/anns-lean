module

public import Oka.HyperPageProfile

/-! On a diagonal isolated by the numerical profile, every stage is a bundle and the graded terms come from page two. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 149000
open AnalyticSpace BaseChange Tensor BundleMap ComplexStalk StalkModule LocalRank
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {Y : AnalyticSpace} {S : ShortComplex (SheafOfModules.{0} Y.R)}
open ResidueRank Hyper.Pages
variable {M : SheafOfModules.{0} Y.R} {l n : ℤ}
variable {E : E₂CohomologicalSpectralSequence (SheafOfModules.{0} Y.R)}
variable {H : ℤ → ℕ → ℕ}
variable (t : PageProfile (Y := Y) E l H) (c : Convergence E 0 n M)
variable (d : IsolatedAt (visible H l) n)

def PageProfile.gradedIso (q : ℤ) :
    (E.page 2 le_rfl).X (n-q,q) ≅ c.gr q :=
  graded q c le_rfl (t.confined.stops d q)

def PageProfile.oneIso (q : ℕ) (g : SingleAt (visible H l) n q) :
    M ≅ (E.page 2 le_rfl).X (n-q,q) :=
  survivor c t.confined q d g

include t c

theorem PageProfile.zero (h : ∀ i, ¬ visible H l (n-i) i) : IsZero M :=
  confined_zero c t.confined h

include d

theorem PageProfile.bundle : FiniteLocallyFree (Y := Y) M :=
  diagonal_free c (fun q => t.all_free (n-q) q) (t.confined.stops d)

theorem PageProfile.stage (q : ℤ) : FiniteLocallyFree (Y := Y) (c.obj q) :=
  filtration_free c (fun i => (t.all_free _ _).of_iso (t.gradedIso c d i)) q

theorem PageProfile.sum (y : Y) : fibreRank M y = profileSum H l n := by
  rw [diagonal_rank c (fun q => t.all_free (n-q) q) (t.confined.stops d) y]
  apply Finset.sum_congr rfl
  intro q m
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.mp m).1
  rw [Int.toNat_natCast]
  exact t.rank _ q y

theorem PageProfile.pulled {D : AnalyticSpace} (i : D ⟶ Y) (q : ℤ) :
    ((ShortComplex.mk _ _ (c.comp q)).map (pull i)).ShortExact :=
  diagonal_exact c (fun q => t.all_free (n-q) q) (t.confined.stops d) i q
end Oka.Grauert.AnalyticSpace.Cohomology
