module

public import Oka.HyperChangeRegularity
public import Oka.HyperRingedLadder

/-! For an analytic square the long sequence stays exact after pullback under stalkwise conditions only on the image of the new base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 102000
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

structure RegularImagesAt (f : X ⟶ Y)
    (A : ShortComplex (CochainComplex.Plus (SheafOfModules.{0} X.R))) (y : Y) : Prop where
  left : FlatImagesAt f A.X₁ y
  middle : FlatImagesAt f A.X₂ y
  right : FlatImagesAt f A.X₃ y
  high : HighImagesAt f A.X₂ y

theorem regular_long (a : (forgetSeq A).ShortExact) (k : Z ⟶ Y)
    (u : ∀ z, RegularImagesAt f A (k.base z)) :
    ((longRow (direct f.lift.σ) A a).map (pull k)).Exact :=
  pull_sequence (long_exact _ _ _) k (fun z =>
    ⟨(u z).left,(u z).middle,(u z).right,(u z).high⟩)

variable (a' : SplitDegrees A) (u : ∀ z, RegularImagesAt f A (k.base z))
include a' u

theorem change_middle (l : CommutesInAll s A.X₁) (r : CommutesInAll s A.X₃) :
    CommutesInAll s A.X₂ :=
  baseChange_middle (commutes s.w) A a'.exact (a'.map (pull j)).exact
    (regular_long a'.exact k u) l r

theorem change_left (m : CommutesInAll s A.X₂) (r : CommutesInAll s A.X₃) :
    CommutesInAll s A.X₁ :=
  baseChange_left (commutes s.w) A a'.exact (a'.map (pull j)).exact
    (regular_long a'.exact k u) m r

theorem change_right (l : CommutesInAll s A.X₁) (m : CommutesInAll s A.X₂) :
    CommutesInAll s A.X₃ :=
  baseChange_right (commutes s.w) A a'.exact (a'.map (pull j)).exact
    (regular_long a'.exact k u) l m
end Oka.Grauert.AnalyticSpace.Cohomology
