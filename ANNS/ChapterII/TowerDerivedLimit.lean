module

public import ANNS.ChapterII.TowerLift
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.Algebra.Category.Grp.EnoughInjectives

/-! # ANNS II.3.119. Vanishing of the first right derived limit of a Mittag-Leffler tower -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

abbrev objects := ℕᵒᵖ ⥤ AddCommGrpCat.{u}
abbrev inverseLimit : objects.{u} ⥤ AddCommGrpCat.{u} := lim

theorem enough_towers : EnoughInjectives objects.{u} := by
  constructor
  intro A
  let J := fun n ↦ Injective.under (A.obj n)
  let D := fun n : ℕᵒᵖ ↦ (evaluationRightAdjoint AddCommGrpCat.{u} n).obj (J n)
  let e := fun n : ℕᵒᵖ ↦ evaluationAdjunctionLeft AddCommGrpCat.{u} n
  have : ∀ n, Injective (D n) := fun n ↦ Injective.injective_of_adjoint (e n) (J n)
  let k : ∀ n, A ⟶ D n := fun n ↦ (e n).homEquiv A (J n) (Injective.ι (A.obj n))
  refine ⟨⟨∏ᶜ D,inferInstance,Pi.lift k,?_⟩⟩
  constructor
  intro B f g h
  ext n : 2
  apply (cancel_mono (Injective.ι (A.obj n))).mp
  have he := congrArg (fun t ↦ t ≫ Pi.π D n) h
  have hk : Pi.lift k ≫ Pi.π D n = k n := by simp
  rw [Category.assoc,Category.assoc,hk] at he
  unfold k at he
  erw [← (e n).homEquiv_naturality_left,← (e n).homEquiv_naturality_left] at he
  exact ((e n).homEquiv _ _).injective he

instance additive_limit : inverseLimit.{u}.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts inverseLimit.{u}
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] enough_towers

theorem first_derived_vanishes (A : objects.{u}) (h : ML A) :
    IsZero ((inverseLimit.rightDerived 1).obj A) := by
  let i := Injective.ι A
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hs : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i))
      (inferInstanceAs (Mono i)) (inferInstanceAs (Epi (cokernel.π i)))
  have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under A))
  have e : Epi (inverseLimit.map S.g) := limit_epi hs h
  have a := definition_3_48_injective inverseLimit S.X₂
  have ep := connectingZero_epi inverseLimit hs a
  have z := (proposition_3_47_iii_zero inverseLimit hs).2.2.1.choose
  change IsZero ((inverseLimit.rightDerived 1).obj S.X₁)
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← cancel_epi (connectingZero inverseLimit hs),← cancel_epi (inverseLimit.map S.g),
    Category.comp_id,comp_zero,comp_zero]
  exact z

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
