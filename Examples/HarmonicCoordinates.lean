module

import ANNS.ChapterI.GreeneHarmonicCoordinates

/-! I.8.66. Prescribing the differential and obtaining harmonic charts. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} {P : Divergence n} {U : Set (Chart n)} {x : Chart n}

example (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U)
    (L : Module.Dual ℝ (Chart n)) : ∃ V : Set (Chart n),IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ f : Chart n → ℝ,ContDiffOn ℝ ∞ f V ∧ EqOn (P.delta f) 0 V ∧
        (fderiv ℝ f x).toLinearMap = L :=
  h.prescribe ho hx L

example (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph (Chart n) (Chart n),x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      fderiv ℝ e x = ContinuousLinearMap.id ℝ (Chart n) ∧
      ∀ i : Fin n,EqOn (P.delta (fun y ↦ e y i)) 0 e.source :=
  h.coordinates ho hx
