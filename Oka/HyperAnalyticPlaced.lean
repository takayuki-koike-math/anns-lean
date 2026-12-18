module

public import Oka.HyperPlacedCriterion
public import Oka.HyperChangeShift
public import Oka.HyperChangeRegularity
public import Oka.AnalyticSpaceBaseFlat

/-! The exact coefficient criterion on analytic pullbacks for a sheaf placed in any degree. This includes the flat and mixed base change theorems. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 112000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (s : IsPullback j g f k)
open Hyper.Exchange TraceChange
variable (M : SheafOfModules.{0} X.R)

theorem placed_degree (i : ℤ) (q : ℕ) :
    IsIso (hyperChange s ((place _ i).obj M) (i + q)) ↔ IsIso (BaseChange.change s q M) :=
  (baseChange_shift_iff (commutes s.w) (placeShift M i).hom q (i+q) rfl).trans
    (placed_nonneg (commutes s.w) X.scalars W.scalars M q)

theorem placed_criterion (i : ℤ) :
    CommutesInAll s ((place _ i).obj M) ↔ ∀ q, IsIso (BaseChange.change s q M) :=
  (baseChange_shifts (commutes s.w) (placeShift M i).hom).trans
    (placed_all (commutes s.w) X.scalars W.scalars M)

theorem CommutesInAll.of_iso (e : K ≅ L) (h : CommutesInAll s K) :
    CommutesInAll s L := by
  intro n
  have := h n
  exact IsIso.of_isIso_fac_left (hyperChange_natural s e.hom n)

variable {M} (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem placed_flat (l : ∀ z, BaseChange.FlatAt k z) (i : ℤ) :
    CommutesInAll s ((place _ i).obj M) :=
  (placed_criterion s M i).mpr (BaseChange.flat_change s h m l)

theorem placed_mixed (l : ∀ q z, BaseChange.FlatAt k z ∨
    (RegularSequence.FlatAlong f.lift M (k.base z) X.scalars ∧ Good f.lift q (k.base z) X.scalars M)) (i : ℤ) :
    CommutesInAll s ((place _ i).obj M) :=
  (placed_criterion s M i).mpr (fun q => BaseChange.mixed s h m q (l q))
end Oka.Grauert.AnalyticSpace.Cohomology
