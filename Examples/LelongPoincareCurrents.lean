import ANNS.ChapterIII.LelongPoincare

open TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry AnalyticGeometry AnalyticGeometry.Integration
open ComplexGeometry.AnalyticGeometry.Integration.Source
open Lelong DivisorCurrent

variable {R : LocRingSpC} {n : ℕ} (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)
    (f : Sections R.space ⊤) (hf : Regular f)

example (input : Resolution.DesingularizationInput) :
    ∃! T,Formula h a C K f hf T :=
  theorem_2_99 h a C K f hf input

example (hn : n = 1) : ∃! T, Formula h a C K f hf T :=
  of_small h a C K f hf hn.le

example (T : StrongDual ℂ (Test h a C K ((n-1)*2)))
    (ht : IsDivisorIntegral h a C K (Lelong.div h f hf) T)
    (q : R.space) (S : CoeffCurrent (domain h a q))
    (hs : Matches h a C K T q S) :
    Lelong.ddc (logDistribution h a q f) = S :=
  (formula_173 ((Principal.regular_section h f).mpr hf) ht hs).1

example (T : StrongDual ℂ (Test h a C K ((n-1)*2)))
    (ht : IsDivisorIntegral h a C K (Lelong.div h f hf) T)
    (q : R.space) : ∃! S,Matches h a C K T q S :=
  unique_coefficients ((Principal.regular_section h f).mpr hf) ht q
