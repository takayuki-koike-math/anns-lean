import ANNS.ChapterIII.BochnerKodairaNakano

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

variable (hg : g.Kahler)

include hg in
example (U : Opens X) : box g h U = boxPrime g h U + nakano g h U :=
  formula_177 g h hg U

include hg in
example (u : P.MixedForm ⊤) (hu : Compact u) :
    (∫ x,(point g h (nakano g h ⊤ u) u x).re ∂HodgeVolume.dV g) ≤
      l2Norm g h (anti P ⊤ u) ^ 2 + l2Norm g h (antiDag g h ⊤ u) ^ 2 :=
  estimate_real g h hg hu

include hg in
example (U : Opens X) (p q : ℕ) :
    laplace g h U p q = laplacePrime g h U p q + curvatureA g h U p q :=
  (theorem_2_106 g h hg p q).1 U
