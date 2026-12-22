module

public import Oka.HyperFreeDiagonal
public import Oka.HyperPageIsolate

/-! A numerical profile controls the support of a second page of bundles even over a nonreduced analytic base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 130000
open AnalyticSpace BaseChange Tensor BundleMap ComplexStalk StalkModule LocalRank
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {Y : AnalyticSpace} {S : ShortComplex (SheafOfModules.{0} Y.R)}
open ResidueRank Hyper.Pages
variable {M : SheafOfModules.{0} Y.R} {l n : ℤ}
variable {E : E₂CohomologicalSpectralSequence (SheafOfModules.{0} Y.R)}
variable {H : ℤ → ℕ → ℕ}

def visible (H : ℤ → ℕ → ℕ) (l p q : ℤ) : Prop :=
  0 ≤ q ∧ H (p+l) q.toNat ≠ 0

def profileSum (H : ℤ → ℕ → ℕ) (l n : ℤ) : ℕ :=
  ∑ q ∈ Finset.Icc 0 n, H (n-q+l) q.toNat

theorem bundle_zero (t : FiniteLocallyFree (Y := Y) M)
    (h : ∀ y : Y, fibreRank M y = 0) : IsZero M := by
  apply Leray.zero_support.mpr
  exact Set.eq_empty_of_forall_notMem fun y =>
    (LocalRank.size_zero Y.T Y.scalars M y Y.atlas (RingHom.ext Y.reduce_constant)
      t.coherent.1).mp (h y)

structure PageProfile (E : E₂CohomologicalSpectralSequence (SheafOfModules.{0} Y.R))
    (l : ℤ) (H : ℤ → ℕ → ℕ) : Prop where
  negative : ∀ p q : ℤ, q < 0 → IsZero ((E.page 2).X (p,q))
  free : ∀ (p : ℤ) (q : ℕ), FiniteLocallyFree (Y := Y) ((E.page 2).X (p,q))
  rank : ∀ (p : ℤ) (q : ℕ) (y : Y), fibreRank ((E.page 2).X (p,q)) y = H (p+l) q

variable (t : PageProfile (Y := Y) E l H)
include t

theorem PageProfile.all_free (p q : ℤ) :
    FiniteLocallyFree (Y := Y) ((E.page 2).X (p,q)) := by
  rcases lt_or_ge q 0 with v|v
  · exact free_zero (t.negative p q v)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le v
  exact t.free p q

theorem PageProfile.confined : Confined E (visible H l) := by
  intro p q e
  rcases lt_or_ge q 0 with v|v
  · exact t.negative p q v
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le v
  apply bundle_zero (t.free p q)
  intro y
  rw [t.rank]
  exact not_ne_iff.mp (by simpa [visible] using e)
end Oka.Grauert.AnalyticSpace.Cohomology
