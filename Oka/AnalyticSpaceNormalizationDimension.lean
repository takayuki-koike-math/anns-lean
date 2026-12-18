module

public import Oka.AnalyticSpaceNormalizationMap
public import Oka.FibreDimensionModification

/-! Local dimension strata of the canonical normalization and the dimensions of its branches. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Normalization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Normalize AnalyticDimension AnalyticSets AnalyticSpace.FibreDimension
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] (a : Atlas A)
include a

theorem modification : IsModification (map a).hol :=
  (normalization a).modification

theorem branch_max (p : X) :
    IsGreatest (localDim (functions A) univ '' {z : Branch A | z.base = p})
      (localDim A univ p) :=
  mod_max (modification a) p

theorem strata (d : WithBot ℕ∞) :
    locus A univ d = Branch.base '' locus (functions A) univ d :=
  mod_strata (modification a) d

theorem bounded (n : ℕ) :
    Bounded A univ n ↔ Bounded (functions A) univ n :=
  mod_bounded (modification a) n

theorem pure_iff (n : ℕ) :
    PureDim A univ n ↔ PureDim (functions A) univ n :=
  mod_pure (modification a) n

theorem irreducible_iff :
    Irreducible A univ ↔ Irreducible (functions A) univ :=
  mod_irreducible (modification a)
end Oka.Grauert.AnalyticSpace.Normalization
