import ANNS.ChapterI.CutoffWirtingerRegularity

/-! The combined weak d-bar derivatives are the hypotheses.
Individual real weak derivatives and H1 membership are conclusions. -/

noncomputable section
open MeasureTheory TemperedDistribution ANNS
open scoped SchwartzMap

example (u : Lp ℂ 2 (volume : Measure (WeakWirtinger.Space 3)))
    (g : Fin 3 → Lp ℂ 2 (volume : Measure (WeakWirtinger.Space 3)))
    (hg : ∀ j,(u,g j) ∈ (WeakWirtinger.dbar j).graph) :
    MemSobolev 1 2 (Lp.toTemperedDistributionCLM ℂ volume 2 u) ∧
      ∀ v,u ∈ (WeakJets.weakDerivative volume [v]).domain :=
  ⟨WirtingerSobolev.weak_dbar_l2_regular u g hg,
    WirtingerSobolev.weak_dbar_l2_real_derivative u g hg⟩

example (s : ℝ) (u : 𝓢'(WeakWirtinger.Space 2,EuclideanSpace ℂ (Fin 4)))
    (hu : MemSobolev s 2 u) (hg : ∀ j,MemSobolev s 2 (WirtingerSobolev.dbar j u)) :
    MemSobolev (s+1) 2 u := WirtingerSobolev.dbar_reverse hu hg

/- A cutoff-weighted weak derivative suffices: no global L2 hypothesis on
the unweighted weak d-bar derivative is imposed in this local interface. -/
example (a : 𝓢(WeakWirtinger.Space 2,ℂ))
    (u : Lp (EuclideanSpace ℂ (Fin 4)) 2 (volume : Measure (WeakWirtinger.Space 2)))
    (g : Fin 2 → Lp (EuclideanSpace ℂ (Fin 4)) 2 (volume : Measure (WeakWirtinger.Space 2)))
    (hg : ∀ j,smulLeftCLM (EuclideanSpace ℂ (Fin 4)) a
      (WirtingerSobolev.dbar j (Lp.toTemperedDistributionCLM _ volume 2 u))=
        Lp.toTemperedDistributionCLM _ volume 2 (g j))
    {U : Set (WeakWirtinger.Space 2)} (hU : MeasurableSet U) (ha : ∀ x ∈ U,a x=1) :
    ∃ v : Lp (EuclideanSpace ℂ (Fin 4)) 2 (volume : Measure (WeakWirtinger.Space 2)),
      MemSobolev 1 2 (Lp.toTemperedDistributionCLM _ volume 2 v) ∧
        (v : WeakWirtinger.Space 2 → EuclideanSpace ℂ (Fin 4))=ᵐ[volume.restrict U]
          (u : WeakWirtinger.Space 2 → EuclideanSpace ℂ (Fin 4)) :=
  CutoffWirtinger.h1_representative_on a u g hg hU ha
