module

import ANNS.ChapterI.GreenePoissonRegularity

/-! I.8.66. An order-zero distribution solving a divergence equation with a smooth source. -/

noncomputable section
open ANNS ANNS.GreeneWu ANNS.EllipticLocal ANNS.CoordinatePDE Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} {P : Divergence n} {U : Set (Chart n)}
    {g : Chart n → ℝ} {L : Functional (Chart n)}

example (ho : IsOpen U) (h : P.Good U) (hL : OrderZero U L)
    (hg : ContDiffOn ℝ ∞ g U) (hw : P.WeakPoisson U L g) :
    ∃ u : Chart n → ℝ,ContDiffOn ℝ ∞ u U ∧ EqOn (P.delta u) g U ∧
      ∀ f : Chart n → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
        L f = ∫ y,u y * f y :=
  hw.regularity h ho hg hL

example (h : P.Good U) (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hz : EqOn (P.delta g) 0 U) : UniqueContinuation.Propagates g U :=
  h.propagates ho hg hz
