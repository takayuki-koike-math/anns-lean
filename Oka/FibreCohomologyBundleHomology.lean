module

public import Oka.FibreCohomologyBundleComplex

/-! The homology bundle of a row of higher direct images and its ranks on actual fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {u : M ⟶ N}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {S : ShortComplex (SheafOfModules.{0} X.R)}

variable (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
variable (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
variable (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
include h m l n p c
variable (a : AdaptedComplex f S k) (s : IsPullback j g f k)
variable (t : ∀ z : Z, IsReduced (Z.LocalRing z))
include a s t

theorem AdaptedComplex.ranks (q : ℕ) :
    BundleMap.ConstantRank (Y := Z) (directComplex j g S q).f ∧
    BundleMap.ConstantRank (Y := Z) (directComplex j g S q).g :=
  ⟨a.left.constant_rank h m l n s t q,a.right.constant_rank l n p c s t q⟩

theorem AdaptedComplex.free (q : ℕ) :
    FiniteLocallyFree (Y := Z) (directComplex j g S q).homology :=
  let b := a.ranks h m l n p c s t q
  BundleMap.free_homology (C := directComplex j g S q) b.1 b.2

theorem AdaptedComplex.rank (q : ℕ) (z : Z) :
    fibreRank (directComplex j g S q).homology z = homologyDimension f S (k.base z) q := by
  obtain ⟨b,d⟩ := a.ranks h m l n p c s t q
  apply Nat.add_right_cancel (m := images f S.f (k.base z) q)
  rw [homology_balance S l n]
  exact (congrArg (fibreRank (directComplex j g S q).homology z + ·)
      (a.left.ranks h m l n s q z b).2.1.symm).trans
    ((BundleMap.homology_balance (C := directComplex j g S q) b d z).trans
      (a.right.ranks l n p c s q z d).1)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
