module

public import ANNS.ChapterI.SimplicialOrdinaryCohomology
public import ANNS.ChapterI.SubcomplexQuotientMap

/-! # Universal coefficients with the actual simplicial pullback map

Complex coefficient modules are divisible, as already proved in the
universal-coefficient development. Evaluation on cycles intertwines the
actual cochain restriction and actual chain homology map. In particular,
a proved homology isomorphism yields bijectivity of that cochain map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory
open scoped Simplicial ANNS.DualHomology

namespace ANNS.SimplicialCochains

universe u v
variable (X : SSet.{u}) (F : Type v) [AddCommGroup F] [Module ℂ F]

local instance quotientCycleModule (Z : SSet.{u}) (n : ℕ) :
    Module ℤ (((integerComplex Z).sc n).g.hom.ker) :=
  (((integerComplex Z).sc n).g.hom.ker).module

local instance coefficientDivisible : DivisibleBy F ℤ where
  div x k := (k : ℂ)⁻¹ • x
  div_zero x := by simp
  div_cancel {k} x hk := by
    rw [← Int.cast_smul_eq_zsmul ℂ,smul_smul,mul_inv_cancel₀ (Int.cast_ne_zero.mpr hk),one_smul]

def quotientEvaluationEquiv (n : ℕ) : Cohomology X F n ≃ₗ[ℂ]
    (((integerComplex X).sc n).moduleCatLeftHomologyData.H →ₗ[ℤ] F) :=
  (ordinaryCohomologyEquiv X F n).trans
    (DualHomology.coefficientEquivOfBaer (S := ℂ) (M := F)
      ((integerComplex X).sc n).f.hom ((integerComplex X).sc n).g.hom
      (ChainCohomology.boundary_comp (integerComplex X) n) (Module.Baer.of_divisible F))

theorem quotientEvaluationEquiv_classOf (n : ℕ)
    (c : NonnegativeCohomology.cycles (differential X F) n)
    (x : ((integerComplex X).sc n).g.hom.ker) :
    quotientEvaluationEquiv X F n
        (NonnegativeCohomology.classOf (differential X F) (differential_square X F) n c)
        (Submodule.Quotient.mk x)=(functionEquiv X F n).symm c.val x.val := rfl

variable {X} {Y : SSet.{u}} (f : X ⟶ Y)

theorem functionEquiv_symm_pullback (n : ℕ) (c : Cochain Y F n) :
    (functionEquiv X F n).symm (pullback F f n c)=
      ((functionEquiv Y F n).symm c).comp ((SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ))).f n).hom := by
  apply functional_ext X F n
  intro s
  rw [functionEquiv_symm_generator]
  have he := congrArg (fun k : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (integerComplex Y).X n ↦ k.hom (ULift.up 1))
    (SSet.ι_chainComplexMap_f X Y f (ModuleCat.of ℤ (ULift.{u} ℤ)) s)
  change ((SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ))).f n).hom
      ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1))=
    (Y.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (f.app _ s)).hom (ULift.up 1) at he
  rw [LinearMap.comp_apply,he,functionEquiv_symm_generator]
  rfl

def shortComplexMap (n : ℕ) : (integerComplex X).sc n ⟶ (integerComplex Y).sc n :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map
    (SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ)))

theorem quotientEvaluation_naturality (n : ℕ) (c : Cohomology Y F n) :
    quotientEvaluationEquiv X F n (cohomologyPullback F f n c)=
      (quotientEvaluationEquiv Y F n c).comp (SubcomplexHomology.quotientMap (shortComplexMap f n)) := by
  obtain ⟨a,rfl⟩ := (NonnegativeCohomology.boundaries (differential Y F) (differential_square Y F) n).mkQ_surjective c
  ext z
  obtain ⟨x,rfl⟩ := ((integerComplex X).sc n).moduleCatToCycles.range.mkQ_surjective z
  change quotientEvaluationEquiv X F n
      (NonnegativeCohomology.classOf (differential X F) (differential_square X F) n
        (NonnegativeCohomology.cyclesMap (differential Y F) (differential X F)
          (pullback F f) (pullback_differential F f) n a)) (Submodule.Quotient.mk x)=_
  rw [quotientEvaluationEquiv_classOf,LinearMap.comp_apply]
  change (functionEquiv X F n).symm (pullback F f n a.val) x.val=
    quotientEvaluationEquiv Y F n
      (NonnegativeCohomology.classOf (differential Y F) (differential_square Y F) n a)
      (Submodule.Quotient.mk (SubcomplexHomology.concreteCycles (shortComplexMap f n) x))
  rw [quotientEvaluationEquiv_classOf]
  change (functionEquiv X F n).symm (pullback F f n a.val) x.val=
    (functionEquiv Y F n).symm a.val (((shortComplexMap f n).τ₂).hom x.val)
  rw [functionEquiv_symm_pullback]
  rfl

theorem cohomologyPullback_bijective_of_homology (n : ℕ)
    (h : Function.Bijective (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom) :
    Function.Bijective (cohomologyPullback F f n) := by
  have hq := SubcomplexHomology.quotientMap_bijective_of_homologyMap (shortComplexMap f n) h
  let e := LinearEquiv.ofBijective (SubcomplexHomology.quotientMap (shortComplexMap f n)) hq
  let a := quotientEvaluationEquiv Y F n
  let b := quotientEvaluationEquiv X F n
  let k := AlgebraicTopology.complexHomCongrLeft (F := F) e.symm
  have he : cohomologyPullback F f n=b.symm.toLinearMap ∘ₗ k.toLinearMap ∘ₗ a.toLinearMap := by
    apply LinearMap.ext
    intro c
    apply b.injective
    change b (cohomologyPullback F f n c)=b (b.symm (k (a c)))
    rw [LinearEquiv.apply_symm_apply]
    exact quotientEvaluation_naturality F f n c
  rw [he]
  exact b.symm.bijective.comp (k.bijective.comp a.bijective)

end ANNS.SimplicialCochains
