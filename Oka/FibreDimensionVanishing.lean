module

public import Oka.FibreDimensionSupport
public import Oka.DimensionVanishingCompact

/-! The support of the q-th higher direct image lies in the analytic locus of fibres of dimension at least q. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

open AnalyticDimension CohomologicalDimension

variable {M N : SheafOfModules.{0} X.R} (h : ProperSupport f.base M) (mC : Coherent X.R M)
include h mC

theorem relative_le (y : Y) (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) d) :
    relative M y X.atlas h ≤ d :=
  DimensionVanishing.cd_le X.atlas
    (analytic_fibre_support f.hol X.T X.atlas Y.atlas mC y)
    (h.compact isCompact_singleton) b

theorem above_dimension (y : Y)
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) d) (s : moduleSupport N ⊆ moduleSupport M)
    (mN : Coherent X.R N) (hk : d < k) : y ∉ moduleSupport ((image f k).obj N) :=
  vanishes f.lift M k y X.atlas Y.atlas h ((FibreDimension.relative_le h mC y b).trans_lt hk) s mN

theorem support_le_jump (k : ℕ) :
    moduleSupport ((image f (k+1)).obj M) ⊆ jumpOn f (moduleSupport M) (k+1) := by
  intro y hy
  by_contra r
  have b := (not_jumpOn f (support_analytic_thickening X.T X.atlas mC) y k).mp r
  exact above_dimension h mC y b Subset.rfl mC (Nat.lt_succ_self k) hy
end Oka.Grauert.AnalyticSpace.FibreDimension
