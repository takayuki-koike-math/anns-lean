module

import ANNS.ChapterII.SheafCohomology
import ANNS.ChapterII.FiniteTupleShrinking

/-! ANNS II.3.58, 61, 114 from the pinned mathlib and proved ANNS results.
There is no StacksFrontier dependency or supplied enough-injectives hypothesis. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open ANNS.ChapterII
universe u

section Cohomology
variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)

example : EnoughInjectives (SheafOfModules.{u} R) := proposition_3_58_enoughInjectives X R

example : sheafCohomology X R U 0 ≅ SheafOfModules.evaluation R (op U) :=
  sheafCohomology_zero X R U

example (F : SheafOfModules.{u} R) [Injective F] :
    IsZero ((sheafCohomology X R U 1).obj F) :=
  sheafCohomology_injective X R U F 0
end Cohomology

section Shrinking
variable {X ι : Type*} [TopologicalSpace X] [RegularSpace X] [Finite ι]
    {Z : Set X} (hZ : IsCompact Z)
    (U : ι → Set X) (hU : ∀ j,IsOpen (U j)) (hcover : Z ⊆ ⋃ j,U j)
    (W : (Fin 2 → ι) → Set X) (hW : ∀ σ,IsOpen (W σ))
    (htrace : ∀ σ,W σ ∩ Z=(⋂ k,U (σ k)) ∩ Z)

-- All double intersections are controlled simultaneously, with full closure containment.
example : ∃ V : ι → Set X,(∀ j,IsOpen (V j)) ∧ Z ⊆ ⋃ j,V j ∧
    (∀ j,closure (V j) ⊆ U j) ∧ ∀ σ : Fin 2 → ι,(⋂ k,V (σ k)) ⊆ W σ :=
  lemma_3_114 hZ 1 U hU hcover W hW htrace
end Shrinking
