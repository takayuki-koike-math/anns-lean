module

public import Oka.HyperPrefixReadout

/-! The support of a prefix image grows in one step only at the support of the corresponding ordinary direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 104000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {y : Y} (m n : ℤ)

theorem long_middle_off {A : ShortComplex (CochainComplex.Plus (SheafOfModules.{0} X.R))}
    (a : (forgetSeq A).ShortExact) (l : y ∉ moduleSupport (originalGroup f A.X₁ n))
    (r : y ∉ moduleSupport (originalGroup f A.X₃ n)) :
    y ∉ moduleSupport (originalGroup f A.X₂ n) := by
  have t := (long_exact (direct f.lift.σ) A a).middle n
  have e : (ShortComplex.mk _ _ (consecutive_zero t)).Exact := t.exact 0
  exact Reduction.exact_support e l r

theorem last_off
    (z : ∀ q : ℕ, m + q = n → y ∉ moduleSupport ((image f q).obj (K.obj.X m))) :
    y ∉ moduleSupport (originalGroup f (lastCut K m).X₁ n) := by
  rcases le_or_gt m n with v|v
  · rw [Locality.support_iso (lastGroupIso f K m n v)]
    exact z _ (by omega)
  · exact (off_test Y.R y).zero (lastGroupZero f K m n v)

theorem prefix_off_step
    (z : ∀ q : ℕ, m + q = n → y ∉ moduleSupport ((image f q).obj (K.obj.X m)))
    (r : y ∉ moduleSupport (originalGroup f (prefixTo K (m-1)) n)) :
    y ∉ moduleSupport (originalGroup f (prefixTo K m) n) := by
  rw [← last_mid K m]
  rw [← last_end K m] at r
  exact long_middle_off f n (last_split K m).exact (last_off f K m n z) r
end Oka.Grauert.AnalyticSpace.Cohomology
