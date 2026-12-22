import ANNS.ChapterIII.HermitianDensityComparison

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


variable (g' : Fundamental.Metric b)

example (e : Dominates g' g) (x : X) (u : Fibre g h n q x) :
    ratio g g' x * ‖changeFibre g h g' n q x u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  formula_185 g h g' e x u

example (e : Dominates g' g) (a : h.IsPositive) (x : X) (u : Fibre g h n (q+1) x) :
    ratio g g' x * inverseEnergy g' h a x (changeFibre g h g' n (q+1) x u) ≤
      inverseEnergy g h a x u :=
  formula_186 g h g' a e x u

example (a : h.IsPositive) (x : X) (u : Fibre g h n 1 x) :
    ratio g g' x * inverseEnergy g' h a x (changeFibre g h g' n 1 x u) =
      inverseEnergy g h a x u :=
  formula_186_eq g h g' a x u

example [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] (f : X → ℝ) :
    (∫ x,f x ∂dV g') = ∫ x,ratio g g' x * f x ∂dV g :=
  integral_change g g' f
