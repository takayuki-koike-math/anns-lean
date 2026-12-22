import ANNS.ChapterIII.HodgeExamples

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle Presentation Hodge DeRham ProjectiveTopology
open scoped ContinuousMap

example {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
    {A : Atlas X} {d : A.Pure 1} (a : Fundamental.Metric d) {g : ℕ}
    (e : X ≃ₕ ANNS.AlgebraicTopology.Cell.Surface.Model g) :
    Module.finrank ℂ ((Tangent.cotangent d).data.HolSections ⊤) = g :=
  (example_2_127 a e).2.2.2.2

example : number (ProjectiveAtlas.standard 2) 1 1 = 1 := by
  rw [example_2_128]
  decide

example (n : ℕ) : singularBetti (CP n) 1 = 0 := by
  rw [projective_betti,ite_eq_right (fun h ↦ (by decide : ¬ Even 1) h.1)]

example {c : ℝ} (h : 0 < c) (k : c < 1) :
    ∀ g : Fundamental.Metric (Hopf.pure h k), ¬ g.Kahler :=
  (Hopf.hopf_surface h k).2.2.2.2
