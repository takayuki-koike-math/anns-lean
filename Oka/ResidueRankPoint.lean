module

public import Oka.ResidueRankCokernel
public import Oka.AnalyticSpaceCohomologyConjugate

/-! The residue cokernel agrees with the vector space cokernel of the transported map at a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.ResidueRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable {P Q : SheafOfModules.{0} pt.R} (p : pt) (v : P ⟶ Q)
variable (a : E ≃ₗ[ℂ] G pt.scalars P p) (b : G pt.scalars Q p ≃ₗ[ℂ] F)

def pointResidue (P : SheafOfModules.{0} pt.R) (p : pt) :
    LocalRank.space pt.T pt.scalars P p ≃ₗ[ℂ] G pt.scalars P p :=
  (residueEquiv (𝟙 pt) p P).trans (stalkIso ((pullIdentity pt).app P) p)

def transportQuotient :
    (F ⧸ LinearMap.range (Cohomology.transport p v a b)) ≃ₗ[ℂ]
      LocalRank.space pt.T pt.scalars (cokernel v) p := by
  have e : Submodule.map b.toLinearMap (LinearMap.range (morph pt.scalars p v)) =
      LinearMap.range (Cohomology.transport p v a b) := by
    unfold Cohomology.transport
    rw [LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr a.surjective)]
  exact (Submodule.Quotient.equiv _ _ b e).symm.trans
    ((ComplexStalk.quotientEquiv pt.scalars p v).trans (pointResidue _ p).symm)

theorem transport_corank :
    Module.finrank ℂ (F ⧸ LinearMap.range (Cohomology.transport p v a b)) = corank v p :=
  (transportQuotient p v a b).finrank_eq

theorem transport_balance [FiniteDimensional ℂ F] :
    corank v p + Module.finrank ℂ (LinearMap.range (Cohomology.transport p v a b)) =
      Module.finrank ℂ F := by
  rw [← transport_corank p v a b]
  exact Submodule.finrank_quotient_add_finrank _
end Oka.Grauert.AnalyticSpace.ResidueRank
