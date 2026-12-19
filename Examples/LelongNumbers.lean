import ANNS.ChapterIII.LelongNumbers

open TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry Plurisubharmonic Plurisubharmonic.LelongNumber
open AnalyticGeometry AnalyticGeometry.Integration

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ} {x : X}
    {U : Opens X} {u : X → WithBot ℝ}

example (a : A.Pure n) (hn : 0 < n) (hu : A.PshOn u U) (hx : x ∈ U)
    (hs : ∃ y ∈ connectedComponentIn (U : Set X) x,u y ≠ ⊥)
    (b : Chart X) (hb : A.Admits b) (hy : x ∈ b.e.source) :
    IsGreatest (rates (u ∘ b.e.symm) (b.e x)) (A.lelong u x) :=
  (Atlas.definition_2_102 hn a hu hx hs hb hy).1

example (a : A.Pure n) (hn : 0 < n) (hu : Atlas.Potential.Valid A ⊤ u) :
    Atlas.Potential.currentNumber (Atlas.Potential.ddc hu) x = A.lelong u x :=
  Atlas.Potential.number_ddc a hn hu x

example (a : A.Pure n) (hn : 0 < n) (T : Atlas.Potential.Global A)
    (c : ℝ) (hc : 0 < c) : IsNowhereDense (Atlas.Potential.level T c) :=
  Atlas.Potential.level_nowhere_dense a hn T hc

open Reduction PlaneCusp
example : origin ∈ singularPart plane curve ∧
    Atlas.Potential.currentNumber
      (Lelong.principal Node.A.manifold Restriction.Axes.surface equation Lelong.Cusp.proper)
        origin = 2 :=
  ⟨Lelong.Cusp.singular,Lelong.Cusp.cusp_number⟩
