module

public import ANNS.ChapterI.IntegralSmoothGeneralComparison
public import ANNS.ChapterI.SmoothSingularChainFunctionals

/-! # I.8.41: integration over ordinary integer singular homology

An ordinary continuous cycle is integrated by its actual homology class
and the proved inverse of the smooth-chain inclusion. On every smooth
integer cycle, this is exactly the finite sum of the original simplex
integrals. Thus no pullback integral along a nonsmooth simplex is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle CategoryTheory
open scoped ContDiff Manifold Simplicial

namespace ANNS.SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance integerPairingModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance integerPairingModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance integerPairingModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance integerPairingFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

def ordinaryIntegerPeriod (p : ℕ) : ManifoldDeRham.Cohomology A p →ₗ[ℂ]
    ((SimplicialCochains.integerComplex (SmallSingular.singular M)).homology p →ₗ[ℤ] ℂ) :=
  (AlgebraicTopology.complexHomCongrLeft
    (((Integral.SmoothSingular.integerHomologyEquiv E M p).symm.trans
      ((SimplicialCochains.integerComplex (simplicial E M)).sc p).moduleCatHomologyIso.toLinearEquiv).symm)).toLinearMap.comp
    ((SimplicialCochains.quotientEvaluationEquiv (simplicial E M) ℂ p).toLinearMap.comp
      (periodCohomology A p))

theorem ordinaryIntegerPeriod_inclusion (p : ℕ) (α : ManifoldDeRham.Cohomology A p)
    (x : (SimplicialCochains.integerComplex (simplicial E M)).homology p) :
    ordinaryIntegerPeriod A p α
      ((SSet.homologyMap (subcomplex E M).ι (ModuleCat.of ℤ (ULift ℤ)) p).hom x)=
        SimplicialCochains.quotientEvaluationEquiv (simplicial E M) ℂ p (periodCohomology A p α)
          (((SimplicialCochains.integerComplex (simplicial E M)).sc p).moduleCatHomologyIso.hom.hom x) := by
  change SimplicialCochains.quotientEvaluationEquiv (simplicial E M) ℂ p (periodCohomology A p α)
    (((SimplicialCochains.integerComplex (simplicial E M)).sc p).moduleCatHomologyIso.toLinearEquiv
    ((Integral.SmoothSingular.integerHomologyEquiv E M p).symm
      (Integral.SmoothSingular.integerHomologyEquiv E M p x)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

local instance integerPairingCyclesModule (p : ℕ) : Module ℤ (IntegerCycles (E := E) (M := M) p) :=
  ((SimplicialCochains.integerComplex (simplicial E M)).sc p).g.hom.ker.module

def smoothIntegerCycleClass (p : ℕ) (z : IntegerCycles (E := E) (M := M) p) :
    (SimplicialCochains.integerComplex (simplicial E M)).homology p :=
  ((SimplicialCochains.integerComplex (simplicial E M)).sc p).moduleCatHomologyIso.inv.hom
    (Submodule.Quotient.mk z)

theorem ordinaryIntegerPeriod_smooth_cycle (p : ℕ) (z : IntegerCycles (E := E) (M := M) p)
    (α : ManifoldDeRham.cycles A p) :
    ordinaryIntegerPeriod A p (ManifoldDeRham.classOf A p α)
      ((SSet.homologyMap (subcomplex E M).ι (ModuleCat.of ℤ (ULift ℤ)) p).hom
        (smoothIntegerCycleClass p z))=integerChainCurrent A p z.val α.val := by
  rw [ordinaryIntegerPeriod_inclusion]
  change SimplicialCochains.quotientEvaluationEquiv (simplicial E M) ℂ p
    (periodCohomology A p (ManifoldDeRham.classOf A p α))
    (((SimplicialCochains.integerComplex (simplicial E M)).sc p).moduleCatHomologyIso.toLinearEquiv
    (((SimplicialCochains.integerComplex (simplicial E M)).sc p).moduleCatHomologyIso.toLinearEquiv.symm
      (Submodule.Quotient.mk z)))=_
  rw [LinearEquiv.apply_symm_apply]
  exact (cyclePeriod_evaluation A p z α).symm

end ANNS.SmoothSingular
