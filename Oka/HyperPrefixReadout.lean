module

public import Oka.HyperFlatBaseChange
public import Oka.HyperSupport
public import Oka.HyperTermwise

/-! Cohomology below the upper cut agrees with the full image. The last quotient is computed by a single ordinary higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 115000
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

def prefixIso (m n : ℤ) (h : n < m) :
    originalGroup f K n ≅ originalGroup f (prefixTo K m) n :=
  let z : originalGroup f (Hyper.Terms.window K ⊥ ⊤) n ⟶ originalGroup f (prefixTo K m) n :=
    (directCoh f.lift.σ n).map (upperCut K m).g
  let _ : IsIso z := prefix_edge (direct f.lift.σ) K m n h
  (directCoh f.lift.σ n).mapIso (wholeWindow K).symm ≪≫ asIso z

def lastGroupIso (m n : ℤ) (e : m ≤ n) :
    originalGroup f (lastCut K m).X₁ n ≅ (image f (n-m).toNat).obj (K.obj.X m) :=
  (directCoh f.lift.σ n).mapIso (lastIso K m) ≪≫
    (derivedH (direct f.lift.σ) n).mapIso (placeIso (K.obj.X m) m) ≪≫
    singleNonnegative _ _ _ _ e

theorem lastGroupZero (m n : ℤ) (e : n < m) :
    IsZero (originalGroup f (lastCut K m).X₁ n) := by
  have u : ((place _ m).obj (K.obj.X m)).obj.IsStrictlyGE m :=
    inferInstanceAs (CochainComplex.IsStrictlyGE ((HomologicalComplex.single _ (.up ℤ) m).obj (K.obj.X m)) m)
  exact (strict_zero (direct f.lift.σ) _ m u n e).of_iso
    ((directCoh f.lift.σ n).mapIso (lastIso K m))

theorem original_coherent (p : ∀ i, ProperSupport f.base (K.obj.X i))
    (c : ∀ i, Coherent X.R (K.obj.X i)) (n : ℤ) : Coherent Y.R (originalGroup f K n) :=
  (IsComplexSpace.of_space X).cochain_support (IsComplexSpace.of_space Y)
    (σ := f.lift.σ) f.constants K p c n
end Oka.Grauert.AnalyticSpace.Cohomology
