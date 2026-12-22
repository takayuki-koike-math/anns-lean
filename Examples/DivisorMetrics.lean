import ANNS.ChapterIII.DivisorMetrics

noncomputable section

open TopologicalSpace ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open AnalyticGeometry.Integration AnalyticGeometry.Integration.DivisorCurrent
open Source (Centers Test)
open Cartier Cartier.Twist DivisorMetric

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} (D : Weil.Divisor A.object) (g : (divisorBundle D).data.Metric)
    {n : ℕ} (r : A.Pure n) (C : Centers A.manifold (chartDim r)) (K : CompactExhaustion X)

example : CurrentDR.Integrable (divisorBundle D).data (logD D g) :=
  logD_integrable D g

example : CurrentDR.ofClosed (divisorBundle D).data 2 (intrinsicD D) = imageD D :=
  intrinsic_class D

example : intrinsicD D - smoothChern g =
    CurrentDR.boundary (divisorBundle D).data 1 (CurrentDR.primitive (logD_integrable D g)) :=
  intrinsic_exact D g

example {T : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2))}
    (ht : IsDivisorIntegral A.manifold (chartDim r) C K D T)
    (q : X) (u : Adapted D) :
    let d := adaptedWindow D r q u
    Lelong.LocalFormula.ReadsCurrent A.manifold (chartDim r) C K T q
      (curvature g d + dd d.domain (logD D g ∘ d.e.symm)) :=
  formula_195 D g r q C K ht u

example (hn : n = 1) : ∃! T, RepresentsDivisor D r C K T :=
  lemma_2_139_small D r C K hn.le

example (hD : Weil.Effective D) :
    (singular (ofWeil A.manifold D) (effective_of_weil D hD) g).Semipositive :=
  positive _ _ _
