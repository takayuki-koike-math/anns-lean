module

import ANNS.ChapterI.GreeneSolverEvaluation

/-! I.8.66. Smooth local solutions and continuous directional evaluation. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} {P : Divergence n} {U : Set (Chart n)} {x : Chart n}

example (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U) (i : Fin n) (v : Chart n) :
    ∃ (D : Compacts (Chart n)) (T : SmoothSupported.Space D →L[ℝ] ℝ),
      x ∈ interior (D : Set (Chart n)) ∧ ∀ b,∃ f : Chart n → ℝ,
        ContDiffOn ℝ ∞ f (interior (D : Set (Chart n))) ∧
        EqOn (P.weighted f) (fun y ↦ (b y).re) (interior (D : Set (Chart n))) ∧
        T b = fderiv ℝ f x v := by
  obtain ⟨D,hx',hs,⟨S⟩⟩ := h.local_solver ho hx i
  obtain ⟨u,T,ht⟩ := S.jet (h.mono (interior_subset.trans hs)) isOpen_interior
    interior_subset hx' v
  exact ⟨D,T,hx',fun b ↦ ⟨u b,ht b⟩⟩
