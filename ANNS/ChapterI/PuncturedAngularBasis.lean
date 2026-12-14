module

public import ANNS.ChapterI.PuncturedPeriodQuotient
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Mini-Exercise I.8.48(iii): the angular class is an explicit basis

The basis has one element, exactly the class of (-y dx + x dy)/(x^2+y^2).
The coordinate of a class is its actual circle integral divided by 2 pi.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.PuncturedDeRham
open OpenEuclideanForms

abbrev FirstCohomology := PositiveCohomology (F := ℂ) domain 0

def angularClass : FirstCohomology := Submodule.Quotient.mk angularCycle

theorem two_pi_ne_zero : (2*Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

def angularLinearMap : ℂ →ₗ[ℂ] FirstCohomology where
  toFun c := c • angularClass
  map_add' _ _ := add_smul _ _ _
  map_smul' c d := (smul_smul c d angularClass).symm

theorem angularLinearMap_period (c : ℂ) :
    firstCohomologyEquiv (angularLinearMap c)=c*(2*Real.pi : ℂ) := by
  change firstCohomologyEquiv (c • angularClass)=_
  rw [map_smul]
  exact congrArg (fun z : ℂ ↦ c*z) firstCohomologyEquiv_angular

theorem angularLinearMap_bijective : Bijective angularLinearMap := by
  constructor
  · intro a b h
    apply mul_right_cancel₀ two_pi_ne_zero
    simpa only [angularLinearMap_period] using congrArg firstCohomologyEquiv h
  · intro c
    refine ⟨firstCohomologyEquiv c/(2*Real.pi : ℂ),?_⟩
    apply firstCohomologyEquiv.injective
    rw [angularLinearMap_period,div_mul_cancel₀ _ two_pi_ne_zero]

def angularEquiv : ℂ ≃ₗ[ℂ] FirstCohomology :=
  LinearEquiv.ofBijective angularLinearMap angularLinearMap_bijective

def angularBasis : Module.Basis (Fin 1) ℂ FirstCohomology :=
  (Module.Basis.singleton (Fin 1) ℂ).map angularEquiv

theorem angularBasis_apply (i : Fin 1) : angularBasis i=angularClass := by
  rw [angularBasis,Module.Basis.map_apply,Module.Basis.singleton_apply]
  change (1 : ℂ) • angularClass=angularClass
  exact one_smul _ _

theorem class_eq_period_smul (c : FirstCohomology) :
    c=(firstCohomologyEquiv c/(2*Real.pi : ℂ)) • angularClass := by
  apply firstCohomologyEquiv.injective
  change firstCohomologyEquiv c=firstCohomologyEquiv (angularLinearMap _)
  rw [angularLinearMap_period,div_mul_cancel₀ _ two_pi_ne_zero]

theorem miniExercise_I_8_48_iii : ∃ b : Module.Basis (Fin 1) ℂ FirstCohomology,
    ∀ i,b i=angularClass := ⟨angularBasis,angularBasis_apply⟩

end ANNS.PuncturedDeRham
