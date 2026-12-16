import ANNS.ChapterII.SoftRingModules
import ANNS.ChapterII.LogarithmCrossings

open ANNS.ChapterII ANNS.ChapterII.SheafModules CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
universe u
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F : SheafOfModules.{u} R)

example [Injective F] : IsFlabby R F := injective_isFlabby R F

example (h : IsFlabby R F) (U : Opens X) :
    IsZero ((sheafCohomology X R U 2).obj F) := proposition_3_63_i R U h 2 (by decide)

variable [ParacompactSpace X] [T2Space X]

example (h : IsFine R F) : IsZero ((sheafCohomology X R ⊤ 1).obj F) :=
  (proposition_3_63_iii R F h).2 _ (by decide)

example (h : IsSoft R (Regular R)) :
    IsSoft R F ∧ ∀ q : ℕ, 0 < q → IsZero ((sheafCohomology X R ⊤ q).obj F) :=
  proposition_3_63_iv R F h

example {S : ShortComplex (SheafOfModules.{u} R)} (h : S.ShortExact)
    (h₁ : IsSoft R S.X₁) (h₂ : IsSoft R S.X₂) :
    Function.Surjective (S.g.val.app (op ⊤)) ∧ IsSoft R S.X₃ :=
  ⟨global_surjective_of_soft_kernel R h h₁, quotient_soft R h h₁ h₂⟩
