module

public import ANNS.ChapterI.SimplicialCochainIso

/-! # Homeomorphisms on the actual ordinary singular cohomology quotient -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace ANNS.AlgebraicTopology

universe u v
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (F : Type v) [AddCommGroup F] [Module ℂ F] (e : X ≃ₜ Y)

def singularHomeomorphEquiv (n : ℕ) : SingularCohomology Y F n ≃ₗ[ℂ] SingularCohomology X F n :=
  (singularFunctionCohomologyEquiv Y F n).symm.trans
    ((SimplicialCochains.cohomologyIso F
      (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e)) n).trans
        (singularFunctionCohomologyEquiv X F n))

theorem singularHomeomorphEquiv_function (n : ℕ)
    (a : SimplicialCochains.Cohomology (TopCat.toSSet.obj (TopCat.of Y)) F n) :
    singularHomeomorphEquiv F e n (singularFunctionCohomologyEquiv Y F n a)=
      singularFunctionCohomologyEquiv X F n
        (SimplicialCochains.cohomologyIso F
          (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e)) n a) := by
  simp only [singularHomeomorphEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

end ANNS.AlgebraicTopology
