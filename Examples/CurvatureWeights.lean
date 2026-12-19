import ANNS.ChapterIII.CurvatureWeights

open Bundle ANNS.ChapterIII ComplexGeometry HolBundle HolBundle.Presentation
open ComplexTangent Plurisubharmonic

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]
    {L : Presentation A V 1} (h : L.Metric) (a b : L.Display)

example : A.PshOn (Plane.ofReal (h.weight a)) a.base ↔ h.SemipositiveCurvature a :=
  h.psh_iff_curvature a

example : A.StrictPshOn (Plane.ofReal (h.weight a)) a.base ↔ h.PositiveCurvature a :=
  h.strict_iff_curvature a

example (hp : ∀ x : X,∃ a : L.Display,x ∈ a.base ∧
    A.StrictPshAt (Plane.ofReal (h.weight a)) x) : h.PositiveCurvature b :=
  h.positive_iff_cover.mpr hp b
