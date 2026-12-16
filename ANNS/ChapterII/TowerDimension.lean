module

public import ANNS.ChapterII.TowerEpimorphic

/-! # ANNS II.3.119. Cohomological dimension one of sequential limits -/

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

attribute [local instance] enough_towers

theorem ml_quotient {A B : objects.{u}} (p : A ⟶ B) [Epi p] (h : ML A) : ML B := by
  intro j
  obtain ⟨i,f,hf⟩ := h j
  refine ⟨i,f,?_⟩
  rintro k g _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := (AddCommGrpCat.epi_iff_surjective (p.app i)).mp inferInstance x
  obtain ⟨z,hz⟩ := hf g (show A.map f y ∈ Set.range ((A ⋙ CategoryTheory.forget _).map f)
    from ⟨y,rfl⟩)
  refine ⟨p.app k z,?_⟩
  exact (ConcreteCategory.congr_hom (p.naturality g) z).symm.trans
    ((congrArg (p.app j) hz).trans (ConcreteCategory.congr_hom (p.naturality f) y))

theorem derived_above_one (A : objects.{u}) (n : ℕ) :
    IsZero ((inverseLimit.rightDerived (n+2)).obj A) := by
  induction n generalizing A <;> (
    let i := Injective.ι A
    let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
    have hs : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i))
        (inferInstanceAs (Mono i)) (inferInstanceAs (Epi (cokernel.π i)))
    have hj : Injective S.X₂ := inferInstanceAs (Injective (Injective.under A))
    have hg := hs.epi_g
    have a := definition_3_48_injective inverseLimit S.X₂
    first
    | exact (first_derived_vanishes _ (ml_quotient S.g
        (ml_of_surj S.X₂ (fun n ↦ transition_surjective _ _)))).of_iso
          (dimensionShift inverseLimit hs a 1 (by decide)).symm
    | rename_i n ih
      exact (ih S.X₃).of_iso (dimensionShift inverseLimit hs a (n+2) (by omega)).symm)

theorem ml_acyclic (A : objects.{u}) (h : ML A) : definition_3_48 inverseLimit A := by
  intro q hq
  match q with
  | 0 => exact False.elim (Nat.lt_irrefl _ hq)
  | 1 => exact first_derived_vanishes A h
  | n+2 => exact derived_above_one A n

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
