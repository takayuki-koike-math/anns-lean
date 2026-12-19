import ANNS.ChapterIII.LelongIdeals

open TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Integration Integration.Lelong Plurisubharmonic.LelongNumber
open Atlas.Potential LocRingSpC QuotientCoherence

variable {R : LocRingSpC} {n : ℕ} [NeZero n] {h : IsComplexManifold R}
    {U : Opens R.space} {x : R.space} {ι : Type} [Fintype ι]
    {v : ι → R.space → ℂ} {S : Global h.chart.atlas}

example (a : h.chart.atlas.Pure n) {s : ι → Sections R.space U}
    (hs : SystemValues (R := R) s v) (hx : x ∈ U)
    (hn : ∃ i,germAt R hx (s i) ≠ 0) :
    h.chart.atlas.lelong (system v) x = ((orderMin (R := R) s hx).toNat : ℝ) :=
  (remark_2_104 (h := h) a hs hx hn).1

example (a : h.chart.atlas.Pure n) (P : Weil.Component R)
    {s : ι → Sections R.space ⊤} (hs : SystemValues (R := R) s v)
    (hn : SystemRegular (R := R) s) :
    Siu.divisorial h (currentOfSystem h a hs hn) P = ((primeMin (R := R) s P).toNat : ℝ) :=
  system_divisorial (h := h) a P hs hn

example (a : h.chart.atlas.Pure n) (ha : AnalyticSingularities h S)
    {c : ℝ} (hc : 0 < c) : AnalyticSubset R (level S c) :=
  ha.levels a c hc

example : Siu.Residual Node.A.manifold IsolatedPole.modelCurrent 2 :=
  Siu.PlaneExample.residual_example.2.2.1
