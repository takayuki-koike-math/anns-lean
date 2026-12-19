import ANNS.ChapterIII.TopKahlerEstimate

open TopologicalSpace Bundle ANNS.ChapterIII ComplexTangent
open ComplexGeometry ComplexGeometry.HolBundle
open HolBundle.Presentation.Hodge

variable {X : Type} [TopologicalSpace X] 
    {A : Atlas X} {n q : ℕ} {b : A.Pure n}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    (g : Fundamental.Metric b) (h : P.Metric)

open MeasureTheory

open HodgeVolume
open scoped InnerProductSpace


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open scoped LinearPMap

example (hg : g.Kahler)
    (hc : ∃ G : Fundamental.Metric b, G.Complete ∧ G.Kahler) (hp : h.IsPositive)
    (e : q+1 ≤ n) {u : L2Forms g h n (q+1)}
    (hu : u ∈ (dolbeault g h n (q+1)).ker)
    (hi : Integrable (weight g h (gammaSum g h e) u) (dV g)) :
    ∃ f,(f,u) ∈ (dolbeault g h n q).graph ∧
      ‖f‖ ^ 2 ≤ ∫ x,weight g h (gammaSum g h e) u x ∂dV g :=
  theorem_2_111 g h hg hc hp e hu hi

example (hg : g.Kahler)
    (hc : ∃ G : Fundamental.Metric b, G.Complete ∧ G.Kahler) (hp : h.IsPositive)
    (e : q+1 ≤ n) {u : L2Forms g h n (q+1)}
    (hu : u ∈ (dolbeault g h n (q+1)).ker)
    {v : ∀ x,Fibre g h n (q+1) x} (hv : Represents g h u v)
    (hi : Integrable (fun x ↦ ‖v x‖ ^ 2 / gammaSum g h e x) (dV g)) :
    ∃ f,(f,u) ∈ (dolbeault g h n q).graph ∧
      ‖f‖ ^ 2 ≤ ∫ x,‖v x‖ ^ 2 / gammaSum g h e x ∂dV g :=
  estimate_rep g h hg hc hp e hu hv hi
