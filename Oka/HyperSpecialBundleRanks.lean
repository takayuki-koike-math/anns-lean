module

public import Oka.HyperSpecialBundles

/-! The bundle ranks for any test over a stratum are the dimensions of the kernel, image and cokernel of the actual specialization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 118000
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
variable (s : IsPullback j g f k)
variable (o : IsPullback a b f (i ≫ k))
variable (h : SpecialDegree f K k n)

include p l

theorem special_bundle_ranks (v : UniversalDegree f K k n)
    (c : ConstantRank (Y := Z) (hyperChange s K n)) (z : Z) :
    fibreRank (kernel (hyperChange s K n)) z = specialKernel f K (k.base z) n ∧
    fibreRank (Abelian.image (hyperChange s K n)) z = specialRank f K (k.base z) n ∧
    fibreRank (cokernel (hyperChange s K n)) z = specialDefect f K (k.base z) n := by
  have r := c.rank_corank z
  have m := c.rank_nullity z
  have w : fibreRank ((pull k).obj (originalGroup f K n)) z =
      specialSource f K (k.base z) n := size_pull k _ z
  have b := special_corank p l s v z
  rw [v.rank p l s,b] at r
  rw [w] at m
  have l₁ := special_balance p l (k.base z) n
  have l₂ := special_nullity p l (k.base z) n
  exact ⟨by omega,by omega,b⟩

include h

theorem SpecialDegree.ranks (z : Z) :
    fibreRank (kernel (hyperChange s K n)) z = specialKernel f K (k.base z) n ∧
    fibreRank (Abelian.image (hyperChange s K n)) z = specialRank f K (k.base z) n ∧
    fibreRank (cokernel (hyperChange s K n)) z = specialDefect f K (k.base z) n :=
  special_bundle_ranks p l s h.stable (h.constant_rank p l s) z

theorem SpecialDegree.further_ranks (x : D) :
    fibreRank (kernel (hyperChange o K n)) x = specialKernel f K (k.base (i.base x)) n ∧
    fibreRank (Abelian.image (hyperChange o K n)) x = specialRank f K (k.base (i.base x)) n ∧
    fibreRank (cokernel (hyperChange o K n)) x = specialDefect f K (k.base (i.base x)) n :=
  special_bundle_ranks p l o (UniversalDegree.restrict h.stable i) (h.further_rank p l o) x
end Oka.Grauert.AnalyticSpace.Cohomology
