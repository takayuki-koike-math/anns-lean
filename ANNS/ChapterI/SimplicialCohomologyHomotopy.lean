module

public import ANNS.ChapterI.SimplicialUniversalCoefficients
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! # Homotopy invariance of the actual complex-coefficient pullback

Universal-coefficient naturality transports equality of the actual
integer homology maps to equality of actual function-cochain quotients.
In particular an arbitrary continuous homotopy is sufficient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.SimplicialCochains

universe u v
variable {X Y : SSet.{u}} (F : Type v) [AddCommGroup F] [Module ℂ F]
    (f g : X ⟶ Y)

theorem cohomologyPullback_eq_of_homology (p : ℕ)
    (h : SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) p=
      SSet.homologyMap g (ModuleCat.of ℤ (ULift.{u} ℤ)) p)
    (x : Cohomology Y F p) : cohomologyPullback F f p x=cohomologyPullback F g p x := by
  apply (quotientEvaluationEquiv X F p).injective
  rw [quotientEvaluation_naturality,quotientEvaluation_naturality]
  have hq : SubcomplexHomology.quotientMap (shortComplexMap f p)=
      SubcomplexHomology.quotientMap (shortComplexMap g p) := by
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := ((integerComplex X).sc p).moduleCatHomologyIso.toLinearEquiv.surjective z
    change SubcomplexHomology.quotientMap (shortComplexMap f p)
      (((integerComplex X).sc p).moduleCatHomologyIso.hom.hom y)=
      SubcomplexHomology.quotientMap (shortComplexMap g p)
        (((integerComplex X).sc p).moduleCatHomologyIso.hom.hom y)
    rw [← SubcomplexHomology.quotientMap_naturality_apply,
      ← SubcomplexHomology.quotientMap_naturality_apply]
    exact congrArg (fun k : (integerComplex X).homology p ⟶ (integerComplex Y).homology p ↦
      ((integerComplex Y).sc p).moduleCatHomologyIso.hom.hom (k.hom y)) h
  rw [hq]

theorem cohomologyPullback_homotopy (H : SSet.Homotopy f g) (p : ℕ) (x : Cohomology Y F p) :
    cohomologyPullback F f p x=cohomologyPullback F g p x :=
  cohomologyPullback_eq_of_homology F f g p (H.congr_homologyMap (ModuleCat.of ℤ (ULift.{u} ℤ)) p) x

end ANNS.SimplicialCochains

namespace ANNS.AlgebraicTopology

universe u v
variable {X Y : TopCat.{u}} (F : Type v) [AddCommGroup F] [Module ℂ F]
    {f g : X ⟶ Y}

theorem singularFunctionPullback_homotopy (H : TopCat.Homotopy f g) (p : ℕ)
    (x : SimplicialCochains.Cohomology (TopCat.toSSet.obj Y) F p) :
    SimplicialCochains.cohomologyPullback F (TopCat.toSSet.map f) p x=
      SimplicialCochains.cohomologyPullback F (TopCat.toSSet.map g) p x :=
  SimplicialCochains.cohomologyPullback_homotopy F _ _ H.toSSet p x

end ANNS.AlgebraicTopology
