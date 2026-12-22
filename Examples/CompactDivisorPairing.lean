import ANNS.ChapterIII.CompactDivisorPairing

noncomputable section
open Set ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry DivisorMetric DivisorMetric.CompactSupport
open CurrentDR HolBundle HolBundle.Presentation ChernProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} {n : ℕ} (b : A.Pure n)
    (D : Weil.Divisor A.object) (hc : IsCompact (Weil.support D))

include b hc in
example : ∃ (h : (divisorBundle D).data.Metric) (a : CompactSupport.Adapted D h),
    Compact.toCurrents (divisorBundle D).data 1 a.alpha = supportedD D a.intrinsic_support := by
  obtain ⟨h,a,e,_⟩ := lemma_2_146 D b hc
  exact ⟨h,a,e⟩

variable [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {h : (divisorBundle D).data.Metric} (a : CompactSupport.Adapted D h)

example (G : Fundamental.Metric b) (η : (divisorBundle D).data.ClosedReal ⊤ ((n-1)*2)) :
    integrate D b a.intrinsic_support ((divisorBundle D).data.asBase η.val) =
      Hodge.integral G (Pairing.wedge ((divisorBundle D).data.asBase (h.chernReal ⊤))
        ((divisorBundle D).data.asBase η.val)) :=
  formula_201 G a η

example (G : Fundamental.Metric b) (f : Fin (n-1) → Factor A)
    (σ : Equiv.Perm (Fin (n-1))) :
    divisorNumber D b hc (f ∘ σ) =
      Hodge.integral G (Pairing.wedge (ChernProduct.curvature h) (product (List.ofFn f))) :=
  (divisorNumber_perm D hc b f σ).trans (formula_204 D hc G a f)

end
