import ANNS.ChapterIII.HermitianManifolds

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open Fundamental

example (h : A.Pure n) (p : X) :
    letI := h.charted
    let D := (h.complexStructure p).baseChange ℂ
    IsCompl (Module.End.eigenspace D Complex.I) (Module.End.eigenspace D (-Complex.I)) :=
  letI := h.charted
  (h.formula_139 p).1

example (h : A.Pure n) : (Tangent.atlas h).Pure (n+n) :=
  Tangent.dimension h

example (h : A.Pure n) : (Tangent.atlas h).Regular A (Tangent.proj h) :=
  Tangent.projection h

example (h : A.Pure n) : Metric h ≃ PositiveForm h := remark_2_6 h

example {h : A.Pure n} (a : Metric h) (x : X) :
    Bidegree.riemannianVolume (a.val x) = (n.factorial:ℂ)⁻¹ • (a.form.val x ^ n) :=
  a.volume x

example {h : A.Pure 1} (w : PositiveForm h) : w.Kahler := w.kahler_curve

example {h : A.Pure n} (a : Metric h) (ha : a.Kahler) (x : X) :
    ∃ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ ∧ x ∈ c.source ∧ c x = 0 ∧
      NormalCoordinates.Formula98 (h.matrixIn a.val c) :=
  a.normal_coordinates ha x
