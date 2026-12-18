module

public import Oka.HyperMapTransition

/-! Actual ranks of the three bundles after an arbitrary further, possibly nonreduced, change of base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 101000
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
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) {φ : K ⟶ L}
variable (h : AdaptedDegree f φ k n) (o : IsPullback a b f (i ≫ k))

include p l q c h o

theorem AdaptedDegree.corank_change (x : D) :
    fibreRank (cokernel ((pushFunctor a b n).map φ)) x =
      hyperCorank f φ (k.base (i.base x)) n :=
  pushed_corank p l q c o φ (UniversalDegree.restrict h.source i)
    (UniversalDegree.restrict h.target i) x

include s

theorem AdaptedDegree.image_rank (x : D) :
    fibreRank (Abelian.image ((pushFunctor a b n).map φ)) x =
      hyperRank f φ (k.base (i.base x)) n := by
  have e := (h.universal_constant p l q c s o).rank_corank x
  have z := UniversalDegree.rank q c o (UniversalDegree.restrict h.target i) x
  apply Nat.add_right_cancel (m := hyperCorank f φ (k.base (i.base x)) n)
  refine (congrArg (_ + ·) (h.corank_change p l q c o x).symm).trans ?_
  exact e.symm.trans (z.trans ((hyper_corank_rank q c φ _ n).symm.trans (Nat.add_comm _ _)))

theorem AdaptedDegree.kernel_rank (x : D) :
    fibreRank (kernel ((pushFunctor a b n).map φ)) x =
      hyperNullity f φ (k.base (i.base x)) n := by
  have e := (h.universal_constant p l q c s o).rank_nullity x
  have z := UniversalDegree.rank p l o (UniversalDegree.restrict h.source i) x
  rw [h.image_rank p l q c s o] at e
  exact Nat.add_right_cancel (e.symm.trans
    (z.trans ((hyper_rank_nullity p l φ _ n).symm.trans (Nat.add_comm _ _))))
end Oka.Grauert.AnalyticSpace.Cohomology
