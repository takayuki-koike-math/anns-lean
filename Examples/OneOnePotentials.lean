import ANNS.ChapterIII.OneOnePotentials

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
open TopologicalSpace ANNS.ChapterIII ComplexTangent
open ComplexGeometry ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {U : Opens X}

example (h : Vanishes A) (w : Smooth.Sections A ⊤ 1 1) (hw : Smooth.Exact w) :
    ∃ f, w = Smooth.hessian f :=
  Smooth.lemma_2_118_general h hw

example (h : Vanishes A) (w : Distribution.Sections A ⊤ 1 1)
    (hw : Distribution.Exact w) (hr : Distribution.bar w = w) :
    ∃ f : Distribution.Sections A ⊤ 0 0, Distribution.bar f = f ∧ w = Complex.I • Distribution.hessian f :=
  Distribution.lemma_2_118_general_real h hw hr

open Plurisubharmonic.PotentialCurrent Hypersurface

example (hx : x ∈ U) (w : Distribution.Sections A U 1 1) (hw : Distribution.Closed w)
    (hr : Distribution.bar w = w) (hp : Distribution.Semipositive w) :
    ∃ a : (line A).Display,x ∈ a.base ∧ ∃ i : a.base ≤ U,
      ∃ u : H a.dim → WithBot ℝ, Potential a.domain u ∧
        (line A).restrictCurrent 1 1 i w = Complex.I • Distribution.hessian
          (Distribution.ofFunction a (Bidegree.regular MeasureTheory.volume a.domain
            (lift (Plurisubharmonic.realValue u)))) :=
  Distribution.local_psh hx hw hr hp
