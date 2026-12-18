module

public import Oka.HyperMixedSequence
public import Oka.HyperPrefixCriterion

/-! Comparison of analytic long sequences with a pointwise choice between flat base change and regularity of the three families of images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 97000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (s : IsPullback j g f k)
open Hyper.Exchange Tensor ComplexStalk StalkModule LocalRank
attribute [local instance] StalkModule.structureAt
attribute [local instance] Hyper.direct_left Hyper.direct_comparison Exchange.complex_additive
variable {A : ShortComplex (CochainComplex.Plus (SheafOfModules.{0} X.R))}
open Hyper.Terms

def MixedImages (f : X ⟶ Y)
    (A : ShortComplex (CochainComplex.Plus (SheafOfModules.{0} X.R))) (k : Z ⟶ Y) : Prop :=
  ∀ z, BaseChange.FlatAt k z ∨ RegularImagesAt f A (k.base z)

theorem mixed_long (a : (forgetSeq A).ShortExact) (u : MixedImages f A k) :
    ((longRow (direct f.lift.σ) A a).map (pull k)).Exact :=
  mixed_sequence k (long_exact _ _ _) (fun z => (u z).imp_right fun v =>
    ⟨v.left,v.middle,v.right,v.high⟩)

variable (a' : SplitDegrees A) (u : MixedImages f A k)
include a' u

theorem mixed_middle (l : CommutesInAll s A.X₁) (r : CommutesInAll s A.X₃) :
    CommutesInAll s A.X₂ :=
  baseChange_middle (commutes s.w) A a'.exact (a'.map (pull j)).exact
    (mixed_long a'.exact u) l r

theorem mixed_left (m : CommutesInAll s A.X₂) (r : CommutesInAll s A.X₃) :
    CommutesInAll s A.X₁ :=
  baseChange_left (commutes s.w) A a'.exact (a'.map (pull j)).exact
    (mixed_long a'.exact u) m r

theorem mixed_right (l : CommutesInAll s A.X₁) (m : CommutesInAll s A.X₂) :
    CommutesInAll s A.X₃ :=
  baseChange_right (commutes s.w) A a'.exact (a'.map (pull j)).exact
    (mixed_long a'.exact u) l m
end Oka.Grauert.AnalyticSpace.Cohomology
