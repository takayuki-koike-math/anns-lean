import ANNS.ChapterIII.WeilDivisorCurrents

open TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry AnalyticGeometry.Integration
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
open scoped ComplexOrder

variable {R : LocRingSpC} {A : Set R.space} {p n : ℕ}
    (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open DivisorCurrent

example (hn : n = 1) (D : Weil.Divisor R) :
    ∃! T,IsDivisorIntegral h a C K D T :=
  small h a C K hn.le D

example (bm : Resolution.DesingularizationInput) (D : Weil.Divisor R)
    (hd : Weil.Effective D) :
    ∃ T : StrongDual ℂ (Test h a C K ((n-1)*2)),IsDivisorIntegral h a C K D T ∧
      PositiveCurrent h a C K (n-1) T := by
  obtain ⟨T,ht,_⟩ := remark_2_98 h a C K bm D
  exact ⟨T,ht,ht.positive hd⟩

example (P : Weil.Component R) {T : StrongDual ℂ (Test h a C K ((n-1)*2))}
    (ht : IsIntegral h a C K P.val (n-1) T) (r : ℤ) :
    IsDivisorIntegral h a C K (r • Principal.single P) (r • T) :=
  ((single_iff P).mpr ht).zsmul r
