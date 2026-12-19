import ANNS.ChapterIII.CompleteKahlerL2

open TopologicalSpace Bundle ANNS.ChapterIII ComplexTangent
open ComplexGeometry ComplexGeometry.HolBundle
open HolBundle.Presentation.Hodge

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SigmaCompactSpace X] [T2Space X]
    {A : Atlas X} {n r : ℕ} {b : A.Pure n}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)] {P : Presentation A V r}
    (g : Fundamental.Metric b) (h : P.Metric)

open MeasureTheory

open HodgeVolume

variable (hc : g.Complete) (hg : g.Kahler) {p q : ℕ}

include hc in
example : (dolbeault g h p q).adjoint = (dolbeaultPair g h p q).dual.maximal :=
  adjoint_of_complete g h hc p q

include hc hg

example {c : ℝ} (hp : 0 < c) (hb : Bounds g h p (q+1) (fun _ ↦ c))
    (u : L2Forms g h p (q+1)) (hu : u ∈ (dolbeault g h p (q+1)).ker) :
    ∃ f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 :=
  theorem_2_107 g h hc hg hp hb u hu

example (c : X → ℝ) (hp : ∀ x, 0 < c x) (hb : Bounds g h p (q+1) c)
    (u : L2Forms g h p (q+1)) (hu : u ∈ (dolbeault g h p (q+1)).ker)
    (hi : Integrable (weight g h c u) (dV g)) :
    ∃ f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ ∫ x,weight g h c u x ∂dV g :=
  remark_2_108 g h hc hg hp hb hu hi

example (hp : PositiveA g h p (q+1))
    (u : L2Forms g h p (q+1)) (hu : u ∈ (dolbeault g h p (q+1)).ker)
    (hi : Integrable (inverseWeight g h hp u) (dV g)) :
    ∃! f, (f,u) ∈ (dolbeault g h p q).graph ∧
      ‖f‖ ^ 2 ≤ (∫ x,inverseWeight g h hp u x ∂dV g) ∧
      ∀ w, (w,u) ∈ (dolbeault g h p q).graph → ‖f‖ ≤ ‖w‖ :=
  inverse_solution g h hc hg hp hu hi
