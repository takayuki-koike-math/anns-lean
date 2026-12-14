module

public import ANNS.ChapterI.IntegralSimplicialUniversalCoefficients
public import Mathlib.Algebra.Module.CharacterModule

/-! # Rational-circle characters detect actual integer homology isomorphisms

Unlike complex vector coefficients, the injective cogenerator Q/Z also
detects torsion. The evaluation and character squares retain the actual
inclusion map on homology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory Function
open scoped Simplicial

namespace ANNS.Integral.SimplicialCochains

universe u
variable {X Y : SSet.{u}} (f : X ⟶ Y)

abbrev CharacterCoefficient := AddCircle (1 : ℚ)

def characterLinear {A : Type*} [AddCommGroup A] [Module ℤ A] (a : CharacterModule A) :
    A →ₗ[ℤ] CharacterCoefficient where
  toFun := a
  map_add' := map_add a
  map_smul' z x := (congrArg a (Int.cast_smul_eq_zsmul ℤ z x)).trans (map_zsmul a z x)

theorem homologyMap_bijective_of_character_pullback (n : ℕ)
    (h : Bijective (cohomologyPullback CharacterCoefficient f n)) :
    Bijective (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom := by
  let φ := shortComplexMap f n
  let q := SubcomplexHomology.quotientMap φ
  let eX := quotientEvaluationEquiv X CharacterCoefficient n
  let eY := quotientEvaluationEquiv Y CharacterCoefficient n
  have hchar : Bijective (CharacterModule.dual q) := by
    constructor
    · intro a b hab
      have he : (characterLinear a).comp q=
          (characterLinear b).comp q := by
        ext x
        exact congrArg (fun c : CharacterModule _ ↦ c x) hab
      have hc : cohomologyPullback CharacterCoefficient f n (eY.symm (characterLinear a))=
          cohomologyPullback CharacterCoefficient f n (eY.symm (characterLinear b)) := by
        apply eX.injective
        rw [quotientEvaluation_naturality,quotientEvaluation_naturality,
          LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
        exact he
      have ha := congrArg eY (h.1 hc)
      rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at ha
      apply CharacterModule.ext
      intro x
      exact LinearMap.congr_fun ha x
    · intro a
      obtain ⟨b,hb⟩ := h.2 (eX.symm (characterLinear a))
      refine ⟨(eY b).toAddMonoidHom,?_⟩
      apply CharacterModule.ext
      intro x
      have he := congrArg eX hb
      rw [quotientEvaluation_naturality,LinearEquiv.apply_symm_apply] at he
      exact LinearMap.congr_fun he x
  have hq : Bijective q := CharacterModule.dual_bijective_iff_bijective.mp hchar
  let a := ((integerComplex X).sc n).moduleCatHomologyIso.toLinearEquiv
  let b := ((integerComplex Y).sc n).moduleCatHomologyIso.toLinearEquiv
  have he : (ShortComplex.homologyMap φ).hom=b.symm.toLinearMap ∘ₗ q ∘ₗ a.toLinearMap := by
    ext x
    apply b.injective
    change b ((ShortComplex.homologyMap φ).hom x)=b (b.symm (q (a x)))
    rw [LinearEquiv.apply_symm_apply]
    exact SubcomplexHomology.quotientMap_naturality_apply φ x
  change Bijective (ShortComplex.homologyMap φ).hom
  rw [he]
  exact b.symm.bijective.comp (hq.comp a.bijective)

end ANNS.Integral.SimplicialCochains
