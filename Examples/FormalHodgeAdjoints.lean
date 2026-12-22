import ANNS.ChapterIII.FormalHodgeAdjoints

open TopologicalSpace Bundle ANNS.ChapterIII ComplexTangent
open ComplexGeometry ComplexGeometry.HolBundle
open HolBundle.Presentation.Hodge

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SigmaCompactSpace X] [T2Space X]
    {A : Atlas X} {n r : ℕ} {b : A.Pure n}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)] {P : Presentation A V r}
    (g : Fundamental.Metric b) (h : P.Metric)

example (u v : P.MixedForm ⊤) (hu : Compact u) :
    l2 g h (starE g P ⊤ (hol h ⊤ (starE g P ⊤ u))) v = l2 g h u (anti P ⊤ v) :=
  anti_formal g h u v (Or.inl hu)

example (B : Module.End ℂ (P.MixedForm ⊤)) (hb : Formal g h (hol h ⊤) B) :
    B = (starE g P ⊤).comp ((anti P ⊤).comp (starE g P ⊤)) :=
  ((mini_2_105 g h).2.1 B).mp hb

example (U : Opens X) (u : P.MixedForm U) :
    lowerE g P U u = (starIso g P U).symm ((omegaForm g P U).wedge (starIso g P U u)) :=
  lambda_eq g u
