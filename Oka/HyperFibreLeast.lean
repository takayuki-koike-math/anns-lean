module

public import Oka.HyperStratumFibre
public import Oka.AnalyticSetsIdentity

/-! Minimality among residue dimensions and equality of all good fibre profiles on an irreducible analytic base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 126000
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
open AnalyticSets

include t

theorem regular_rank (e : y ∉ complexException f K) (n : ℤ) :
    fibreSize f K y n = fibreRank (originalGroup f K n) y :=
  (regularSpecialize t e n).toLinearEquiv.finrank_eq.symm

theorem regular_near (e : y ∉ complexException f K) (n : ℤ) :
    LocalRank.FreeNear (originalGroup f K n) y (fibreSize f K y n) := by
  obtain ⟨v,b⟩ := original_free_near t e n
  rw [regular_rank t e,fibreRank,
    LocalRank.size_of_near Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant) b]
  exact b

variable (r : Irreducible Y.A univ)
include r

theorem fibre_least (e : y ∉ complexException f K) (n : ℤ) (w : Y) :
    fibreSize f K y n ≤ fibreRank (originalGroup f K n) w := by
  have a := LocalRank.analytic Y.T Y.scalars _ Y.atlas (RingHom.ext Y.reduce_constant)
    (original_coherent f K t.proper t.coherent n) (fibreSize f K y n)
  refine r.identity Y.atlas (analytic_univ _) a (mem_univ y) ?_ (mem_univ w)
  obtain ⟨U,u,b⟩ := regular_near t e n
  filter_upwards [U.isOpen.mem_nhds u] with z g _
  exact (LocalRank.size_of_near Y.T Y.scalars _ z Y.atlas (RingHom.ext Y.reduce_constant)
    ⟨U,g,b⟩).symm.le

theorem fibre_equal {w : Y} (e : y ∉ complexException f K) (b : w ∉ complexException f K) :
    fibreSize f K y = fibreSize f K w := by
  ext n
  exact le_antisymm ((fibre_least t r e n w).trans (regular_rank t b n).symm.le)
    ((fibre_least t r b n y).trans (regular_rank t e n).symm.le)
end Oka.Grauert.AnalyticSpace.Cohomology
