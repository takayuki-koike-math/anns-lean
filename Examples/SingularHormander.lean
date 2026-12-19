import ANNS.ChapterIII.SingularHormander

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
    {s : P.SingularMetric} {φ ε : X → ℝ}
    (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x) (hs : SingularLower g s ε)
    {w : ∀ x,Fibre g h n (q+1) x}
    (hw : MeasurableCoefficients g h w) (hz : WeaklyClosed g h w)
    (hm : Integrable (fieldMass g h s w) (dV g))
    (hi : Integrable (fun x ↦ fieldMass g h s w x / degreeFactor (q+1) ε x) (dV g))

include hg hφ in
example : ∃ G : Fundamental.Metric b,G.Complete ∧ G.Kahler :=
  g.complete_of_exhaustion hφ hg

include hg hφ hc hp hs hw hz hm hi

example (reg : RegularizationInput g s ε) : ∃ f,WeakDerivative g h f w ∧
    Integrable (fieldMass g h s f) (dV g) ∧
    (∫ x,fieldMass g h s f x ∂dV g) ≤
      ∫ x,fieldMass g h s w x / ((↑(q+1:ℕ):ℝ) * ε x) ∂dV g := by
  obtain ⟨f,_,hf⟩ := theorem_2_113 g h hg hφ hc hp hs hw hz hm hi reg
  exact ⟨f,hf⟩

example (k : P.Metric) (he : s.Equivalent (Presentation.SingularMetric.ofSmooth k)) :
    ∃ f,Solves187 g h s ε w f :=
  theorem_2_113_smooth g h k hg hφ hc hp hs hw hz hm hi he
