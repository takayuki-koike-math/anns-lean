import ANNS.ChapterIII.PluriharmonicFunctions

open Set ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Pluriharmonic.Metrics

example {X : Type} [TopologicalSpace X] (A : Atlas X) (f : X → ℝ)
    (hp : A.PluriharmonicOn (fun x ↦ (f x : ℂ)) univ) (x : X) :
    ∃ V, x ∈ V ∧ IsOpen V ∧ IsConnected V ∧ V ⊆ univ ∧ A.AsRealPart f V :=
  (Atlas.proposition_2_77 A f isOpen_univ).mp hp x (mem_univ _)

example (x : RealModel 2) :
    ANNS.EuclideanHodge.scalarHodgeLaplacian 4 (h ∘ join 2) x = 0 ∧
      ¬ Pluriharmonic.At h (join 2 x) :=
  ⟨hodge_harmonic x,not_pluriharmonic _⟩

attribute [local instance] Pluriharmonic.Metrics.bundle

example (x : R4) : ANNS.GreeneWu.Beltrami.lap 4 linear x = -2 * Real.exp (-2*x 0) :=
  native_lap x
