module

import ANNS.ChapterII.CofinalIndexLimits
import ANNS.ChapterII.NeighborhoodIndices
import ANNS.ChapterII.FilteredLimitComparison
import ANNS.ChapterII.SetAdjunctionExercise

noncomputable section
open ANNS.ChapterII CategoryTheory Limits TopologicalSpace

example {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsFiltered (NeighborhoodIndex S) :=
  (filtered_iff_directedIndex _).mpr (example_3_20 S)

example {X : Type*} [TopologicalSpace X] (S : Set X)
    (B : Set (NeighborhoodIndex S)) (hB : FundamentalNeighborhoodSystem S B) :
    DirectedIndex B := fundamentalNeighborhoodSystem_directed S B hB

example {C : Type*} [Category C] (F : ℕ ⥤ C) [HasColimit F] (k : ℕ) :
    letI := cofinalInclusion_final (Set.Ici k) (IsCofinal.Ici k)
    Nonempty (colimit (cofinalInclusion (Set.Ici k) ⋙ F) ≅ colimit F) :=
  ⟨cofinalInductiveLimitIso (Set.Ici k) (IsCofinal.Ici k) F⟩

example (F : ℕ × Discrete (Fin 3) ⥤ Type) :
    Function.Bijective
      (colimitLimitToLimitColimit (CategoryTheory.Prod.swap (Discrete (Fin 3)) ℕ ⋙ F)) :=
  proposition_3_35 F

example {X Y : Type*} (f : X → Y) :
    Nonempty (directImageFunctor f ⊣ inverseImageFunctor f) := ⟨imagePreimageAdjunction f⟩

example {X Y : Type*} (f : X → Y) :
    Nonempty (inverseImageFunctor f ⊣ universalImageFunctor f) := ⟨preimageUniversalAdjunction f⟩

example : (fun _ : Bool ↦ ()) '' (⋂ b : Bool, ({b} : Set Bool)) ≠
    ⋂ b : Bool, (fun _ : Bool ↦ ()) '' ({b} : Set Bool) :=
  mini_exercise_3_37_ii_counterexample
