import ANNS.ChapterII.WalkingArrowPaths
import ANNS.ChapterII.TwoInverseLoops
import ANNS.ChapterII.SmoothEqualizer
import ANNS.ChapterII.BinaryUniversalExamples
import ANNS.ChapterII.DirectSumComparison
import ANNS.ChapterII.IntegerSequences

open CategoryTheory CategoryTheory.Limits ANNS.ChapterII

example (C : Type*) [SmallCategory C] [FinCategory C] : definition_3_24 C :=
  example_3_25_finite C

example : definition_3_24 (SingleObj (Multiplicative ℤ)) ∧
    Infinite (SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ)) :=
  ⟨example_3_25_integer, example_3_25_infinite⟩

example (p : OneArrow.L ⟶ OneArrow.R) : p = OneArrow.arrow := OneArrow.unique_arrow p

example : ¬ HasEqualizer Crossing.multiply Crossing.origin := mini_exercise_3_29

example (A B T : Type*) (f : A → T) (g : B → T) :
    ∃! k : A ⊕ B → T, k ∘ Sum.inl = f ∧ k ∘ Sum.inr = g :=
  example_3_32_unique f g

open DirectSum

example : ¬ Nonempty ((⨁ _i : ℕ, ℤ) ≃+ (ℕ → ℤ)) := example_3_33_no_iso

example (I : Type*) [Finite I] : Function.Bijective
    (example_3_33_inclusion ℤ (fun _ : I ↦ ℤ)) :=
  example_3_33_bijective _ _
