module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Ext¹ from a projective presentation

This interface uses mathlib's derived-category `Ext` and its proved long exact
sequence. It supplies the cokernel computation used in Appendix I.5.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ANNS.ExtPresentation

universe w
variable (R : Type*) [CommRing R] {C : Type*} [Category* C] [Abelian C]
    [Linear R C] [HasExt.{w} C] (S : ShortComplex C) (M : C)

/-- Restriction along the first map of a presentation. -/
def restriction : (S.X₂ ⟶ M) →ₗ[R] (S.X₁ ⟶ M) where
  toFun f := S.f ≫ f
  map_add' := by intros; simp
  map_smul' := by intros; simp

/-- The connecting map from Hom to Ext¹, using the extension class of the short exact sequence. -/
def boundary (hS : S.ShortExact) : (S.X₁ ⟶ M) →ₗ[R] Ext S.X₃ M 1 :=
  (hS.extClass.precompOfLinear R M (by rfl)).comp Ext.linearEquiv₀.symm.toLinearMap

/-- Exactness identifies the kernel of the connecting map with restrictions. -/
theorem boundary_ker (hS : S.ShortExact) :
    (boundary R S M hS).ker = (restriction R S M).range := by
  ext f
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ f) (by rfl) hf
    refine ⟨Ext.addEquiv₀ g, ?_⟩
    apply (Ext.mk₀_bijective _ _).injective
    rw [← Ext.mk₀_addEquiv₀_apply g, Ext.mk₀_comp_mk₀] at hg
    exact hg
  · rintro ⟨g, rfl⟩
    change hS.extClass.comp (Ext.mk₀ (S.f ≫ g)) (by rfl) = 0
    simpa only [Ext.mk₀_comp_mk₀] using hS.extClass_comp_assoc (Ext.mk₀ g) (h := by rfl)

/-- A projective middle term makes the connecting map onto Ext¹. -/
theorem boundary_surjective (hS : S.ShortExact) [Projective S.X₂] :
    Function.Surjective (boundary R S M hS) := by
  intro e
  obtain ⟨f, hf⟩ := Ext.contravariant_sequence_exact₃ hS M e
    (Ext.eq_zero_of_projective _) (n₀ := 0) (by rfl)
  refine ⟨Ext.addEquiv₀ f, ?_⟩
  simpa [boundary] using hf

/-- The map on Ext¹ induced by the quotient map of the short exact sequence. -/
def pullback : Ext S.X₃ M 1 →ₗ[R] Ext S.X₂ M 1 :=
  (Ext.mk₀ S.g).precompOfLinear R M (zero_add 1)

/-- Exactness at Ext¹, without a projectivity hypothesis. -/
theorem boundary_range (hS : S.ShortExact) :
    (boundary R S M hS).range = (pullback R S M).ker := by
  ext e
  constructor
  · rintro ⟨f, rfl⟩
    change (Ext.mk₀ S.g).comp (hS.extClass.comp (Ext.mk₀ f) (by rfl)) (zero_add 1) = 0
    exact hS.comp_extClass_assoc (Ext.mk₀ f) (by rfl)
  · intro he
    obtain ⟨f, hf⟩ := Ext.contravariant_sequence_exact₃ hS M e he (n₀ := 0) (by rfl)
    refine ⟨Ext.addEquiv₀ f, ?_⟩
    simpa [boundary] using hf

/-- The cokernel of restriction is the kernel of the induced map on Ext¹. -/
def cokernelEquivExtKernel (hS : S.ShortExact) :
    ((S.X₁ ⟶ M) ⧸ (restriction R S M).range) ≃ₗ[R] (pullback R S M).ker :=
  (Submodule.quotEquivOfEq _ _ (boundary_ker R S M hS).symm).trans
    ((boundary R S M hS).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (boundary_range R S M hS)))

/-- The actual Ext¹ of a projective presentation is the cokernel of restriction on Hom. -/
def extOneEquivCokernel (hS : S.ShortExact) [Projective S.X₂] :
    Ext S.X₃ M 1 ≃ₗ[R] ((S.X₁ ⟶ M) ⧸ (restriction R S M).range) :=
  ((boundary R S M hS).quotKerEquivOfSurjective (boundary_surjective R S M hS)).symm.trans
    (Submodule.quotEquivOfEq _ _ (boundary_ker R S M hS))

end ANNS.ExtPresentation
