import ANNS.ChapterIII.SiuDecomposition

open TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Integration Integration.Source Siu Atlas.Potential

variable {R : LocRingSpC} {n : ℕ} {h : IsComplexManifold R}
    {a : h.chart.atlas.Pure n} {C : Centers h a} {K : CompactExhaustion R.space}
    {T : Siu.Current h a C K} {S : Global h.chart.atlas}

example (input : Resolution.DesingularizationInput) (hl : LocalPotentials h a C K)
    (hi : AnalyticInput h a C K) (hn : 0 < n) (hu : Siu.Positive h a C K T) :
    ∃! D,IsDecomposition h a C K T D :=
  (theorem_2_103 input hl hi hn hu).decomposition

example (hr : Result h a C K T) (hs : Represents h a C K T S)
    {D : Decomposition h a C K} (hd : IsDecomposition h a C K T D)
    (P : Weil.Component R) : D.1 P = sInf (currentNumber S '' P.val) :=
  ((hr.for_potential hs).identify D hd).infimum P

example (hn : 0 < n) (hu : Siu.Positive h a C K T) (hs : Represents h a C K T S)
    (P : Weil.Component R) (H : Siu.Current h a C K)
    (ht : IsIntegral h a C K P.val (n-1) H) :
    Siu.Positive h a C K (T - (divisorial h S P : ℂ) • H) :=
  removal h a C K hn _ _ hu hs P H ht

example {D : Decomposition h a C K} (hd : IsDecomposition h a C K T D)
    {F : DivisorCurrent.Family h a C K ((n-1)*2)} (hf : DivisorCurrent.Terms h a C K F)
    (f : FormTest h a C K) :
    HasSum (fun P : Function.support D.1 ↦ (D.1 P.val : ℂ) * F.term P.val f) (T f - D.2 f) :=
  formula_175 hd hf f

example (b : h.chart.atlas.Pure 1) (S : Global h.chart.atlas) {c : ℝ}
    (hc : 0 < c) : AnalyticSubset R (level S c) :=
  curve_levels (h := h) b S hc
