import ANNS.ChapterIII.SingularHermitianMetrics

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


variable (s : P.SingularMetric) (a d : P.Display)

example (k : P.Metric) (x : X) (u v : V x) :
    (s.rebase k).form x u v = s.form x u v :=
  s.rebase_form k x u v

example (hp : s.Semipositive) (x : X) (ha : x ∈ a.base) (hd : x ∈ d.base) :
    s.pshWeight d hp x = s.pshWeight a hp x +
      ((-Real.log (‖a.coefficient d 0 0 x‖ ^ 2) : ℝ) : WithBot ℝ) :=
  s.psh_transition a d hp ha hd

example (hp : s.Semipositive) :
    Plurisubharmonic.PotentialCurrent.ClosedPositive (s.curvature a) :=
  s.positive_current a hp

example (hp : s.Semipositive) {z : H a.dim} {r R : ℝ} (hr : r < R)
    (hs : Metric.closedBall z R ⊆ a.domain) {y : H a.dim} (hy : y ∈ Metric.ball z r) :
    Monotone (fun j ↦ Real.exp (-s.mollified a z r R j y)) :=
  (s.regularization a hp hr hs).increases y hy

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

example (g' : Fundamental.Metric b) (U : Opens X) (v w : ∀ x,Fibre g h n 0 x) :
    weightedPair g' h s U (fun x ↦ changeFibre g h g' n 0 x (v x))
      (fun x ↦ changeFibre g h g' n 0 x (w x)) = weightedPair g h s U v w :=
  weighted_top_pair g h g' s U.isOpen.measurableSet v w
