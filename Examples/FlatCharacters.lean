module

import ANNS.ChapterI.MonoLines

/-! ANNS I.7.32, I.7.36 with ordinary singular cohomology. -/

noncomputable section
open ANNS

open ANNS.AlgebraicTopology ANNS.CousinData.Flat
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] (b : X) (h : SimpleNeighborhoods X)

example : Classes X Circle ℂ ≃ (Pi1 X b →* Circle) :=
  lemma_7_36_unitary b h

example : Classes X ℂˣ ℂ ≃ SingularCohomology X (Additive ℂˣ) 1 :=
  lemma_7_36_complex_H1 b h

example : SimplyConnectedSpace (localPaths b h).Cover :=
  (localPaths b h).universal

example (ρ : Rep b Circle) :
    Quotient ((localPaths b h).relation (F := ℂ) ρ) ≃ₜ
      ((localPaths b h).suspension ρ).TotalSpace (F := ℂ) :=
  (localPaths b h).quotientHomeomorph ρ
