module

import ANNS.ChapterI.GaugeNative

/-! I.7.26 and I.7.35. The two classification equivalences. -/

noncomputable section
open ANNS

open CousinData

variable (X G F : Type*) [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F]
  [ContinuousSMul G F]

example : BundleClasses X G F ≃ DataClasses X G := mini_exercise_7_26 X G F

example (r : ℕ) : CousinData.Vector.Classes X r ≃ DataClasses X (CousinData.Vector.GLr r) :=
  CousinData.Vector.lemma_7_35 X r

example (c : Cocycle X X G) (a : Change c c X) (h : a.Compatible) :
    c.TotalSpace (F := F) ≃ₜ c.TotalSpace (F := F) := a.glue h
