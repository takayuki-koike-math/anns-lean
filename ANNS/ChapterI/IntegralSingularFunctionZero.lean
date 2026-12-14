module

public import ANNS.ChapterI.IntegralSimplicialCohomologyPrimitives
public import ANNS.ChapterI.SingularPaths

/-! # Closed singular zero-cochains are literally constant on paths

The proof evaluates the already proved actual path boundary. Thus the
constant coefficient edge of a good cover has its prescribed cochain map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators

namespace ANNS.Integral.AlgebraicTopology
open ANNS.Integral.SimplicialCochains ANNS.AlgebraicTopology

universe u v
variable (X : Type u) [TopologicalSpace X] (F : Type v) [AddCommGroup F]

theorem singular_function_path_constant
    (c : Cochain (TopCat.toSSet.obj (TopCat.of X)) F 0)
    (hc : differential (TopCat.toSSet.obj (TopCat.of X)) F 0 c=0)
    {x y : X} (p : Path x y) :
    c (TopCat.toSSetObj₀Equiv.symm x)=c (TopCat.toSSetObj₀Equiv.symm y) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let f := (functionEquiv S F 0).symm c
  have hf : integralDifferential S F 0 f=0 := by
    apply (functionEquiv S F 1).injective
    rw [functionEquiv_differential]
    change differential S F 0 ((functionEquiv S F 0) ((functionEquiv S F 0).symm c))=0
    rw [LinearEquiv.apply_symm_apply]
    exact hc
  have hb := congrArg
    (fun k : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (integralSingularComplex X).X 0 ↦ k.hom (ULift.up 1))
    (pathChain_boundary (ModuleCat.of ℤ (ULift.{u} ℤ)) p)
  simp only [ModuleCat.hom_comp,ModuleCat.hom_sub,LinearMap.comp_apply,LinearMap.sub_apply] at hb
  have hz := LinearMap.congr_fun hf ((pathChain (ModuleCat.of ℤ (ULift.{u} ℤ)) p).hom (ULift.up 1))
  change f (((integralSingularComplex X).d 1 0).hom
    ((pathChain (ModuleCat.of ℤ (ULift.{u} ℤ)) p).hom (ULift.up 1)))=0 at hz
  rw [hb,map_sub] at hz
  change (functionEquiv S F 0).symm c
    ((S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (TopCat.toSSetObj₀Equiv.symm y)).hom (ULift.up 1))-
    (functionEquiv S F 0).symm c
    ((S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (TopCat.toSSetObj₀Equiv.symm x)).hom (ULift.up 1))=0 at hz
  rw [functionEquiv_symm_generator,functionEquiv_symm_generator] at hz
  exact (sub_eq_zero.mp hz).symm

theorem singular_function_closed_constant [PathConnectedSpace X]
    (c : Cochain (TopCat.toSSet.obj (TopCat.of X)) F 0)
    (hc : differential (TopCat.toSSet.obj (TopCat.of X)) F 0 c=0)
    (s t : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) : c s=c t := by
  have h := singular_function_path_constant X F c hc
    (PathConnectedSpace.somePath (TopCat.toSSetObj₀Equiv s) (TopCat.toSSetObj₀Equiv t))
  simpa only [Equiv.symm_apply_apply] using h

def singularConstant : F →ₗ[ℤ] Cochain (TopCat.toSSet.obj (TopCat.of X)) F 0 where
  toFun z _ := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem singularConstant_closed (z : F) :
    differential (TopCat.toSSet.obj (TopCat.of X)) F 0 (singularConstant X F z)=0 := by
  funext s
  simp [differential_apply,singularConstant,Fin.sum_univ_two]

def singularConstantEquiv [PathConnectedSpace X] : F ≃ₗ[ℤ]
    (differential (TopCat.toSSet.obj (TopCat.of X)) F 0).ker :=
  LinearEquiv.ofBijective ((singularConstant X F).codRestrict _ (singularConstant_closed X F)) (by
    let s : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ :=
      TopCat.toSSetObj₀Equiv.symm (Classical.choice (inferInstance : Nonempty X))
    constructor
    · intro z w h
      exact congrArg (fun a : (differential (TopCat.toSSet.obj (TopCat.of X)) F 0).ker ↦ a.val s) h
    · intro c
      refine ⟨c.val s,Subtype.ext ?_⟩
      funext t
      exact singular_function_closed_constant X F c.val c.property s t)

theorem singularConstantEquiv_apply [PathConnectedSpace X] (z : F)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    (singularConstantEquiv X F z).val s=z := rfl

end ANNS.Integral.AlgebraicTopology
