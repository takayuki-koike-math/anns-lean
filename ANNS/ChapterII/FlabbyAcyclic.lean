module

public import ANNS.ChapterII.InjectiveFlabby
public import ANNS.ChapterII.SheafCohomology
public import ANNS.ChapterII.DerivedDimensionShift

/-! # ANNS II.3.63(i). Vanishing on every open by successive injective embeddings -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

section Vanishing

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

theorem first_zero {S : ShortComplex C} (h : S.ShortExact)
    (hi : Injective S.X₂) (he : Epi (F.map S.g)) : IsZero ((F.rightDerived 1).obj S.X₁) := by
  have hz : connectingZero F h = 0 := (cancel_epi (F.map S.g)).mp
    ((proposition_3_47_iii_zero F h).2.2.1.choose.trans (comp_zero).symm)
  have hep := connectingZero_epi F h (definition_3_48_injective F S.X₂)
  rw [hz] at hep
  exact IsZero.of_epi_zero (F.obj S.X₃) ((F.rightDerived 1).obj S.X₁)

theorem acyclic_of_cokernels (P : C → Prop)
    (h : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → Injective S.X₂ →
      Epi (F.map S.g) ∧ P S.X₃)
    {A : C} (ha : P A) : definition_3_48 F A := by
  intro q hq
  induction q generalizing A with
  | zero => exact (Nat.lt_irrefl _ hq).elim
  | succ n ih =>
    let f := Injective.ι A
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hs : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_cokernel f) (by change Mono (Injective.ι A); infer_instance) inferInstance
    have hi : Injective S.X₂ := by change Injective (Injective.under A); infer_instance
    obtain ⟨he,hc⟩ := h S hs ha hi
    cases n with
    | zero => exact first_zero F hs hi he
    | succ k =>
      exact (ih hc (Nat.succ_pos k)).of_iso
        (dimensionShift F hs (definition_3_48_injective F S.X₂) _ (Nat.succ_pos k)).symm

end Vanishing

local instance sectionAdditive (U : Opens X) :
    (SheafOfModules.evaluation.{u} R (op U)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

theorem flabby_acyclic (U : Opens X) {A : SheafOfModules.{u} R} (ha : IsFlabby R A) :
    definition_3_48 (SheafOfModules.evaluation R (op U)) A := by
  refine acyclic_of_cokernels _ (IsFlabby R) ?_ ha
  intro S h h₁ hi
  have h₂ := injective_isFlabby R S.X₂
  exact ⟨(ModuleCat.epi_iff_surjective _).mpr (sections_surjective_of_flabby_kernel R S h U),
    isFlabby_of_shortExact R S h⟩

theorem proposition_3_63_i (U : Opens X) {A : SheafOfModules.{u} R} (ha : IsFlabby R A)
    (q : ℕ) (hq : 0 < q) : IsZero ((sheafCohomology X R U q).obj A) :=
  flabby_acyclic R U ha q hq

end SheafModules

end ANNS.ChapterII
