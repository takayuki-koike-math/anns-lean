import ANNS.ChapterI.TorusGradientEnergy

/-! Complex dimension two: actual quotient derivatives, Haar L2 and the
ANNS first-linear inner product. The periodized convolution uses the same
weak derivative data as the preceding parts of mini-exercise I.8.38.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Function MeasureTheory ANNS ANNS.TorusSmooth ANNS.TorusWirtinger
open scoped ContDiff Laplacian
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

example (f : space 4) :
    Hilbert.innerANNS (toL2 4 (negativeLaplacian (n := 2) f)) (toL2 4 f)=
      (4 : ℂ)*∑ j : Fin 2,((‖toL2 4 (dbar j f)‖^2 : ℝ) : ℂ) := energy_anns (n := 2) f

example (f : space 4) :
    complexCover (negativeLaplacian (n := 2) f)= -(Δ (complexCover (n := 2) f)) :=
  complexCover_negativeLaplacian (n := 2) f

example {θ : WeakWirtinger.Space 2 → ℝ} (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (u : TorusL2.Space 4) (g : Fin 2 → TorusL2.Space 4)
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn univ
      (ComplexTorus.lift (n := 2) (u : _ → ℂ)) (ComplexTorus.lift (n := 2) (g j : _ → ℂ)) j) :
    (∑ j : Fin 2,(‖toL2 4 (derivative (realVector j) (ComplexTorus.smoothPeriodize hc hs u))‖^2+
      ‖toL2 4 (derivative (imagVector j) (ComplexTorus.smoothPeriodize hc hs u))‖^2))=
        4*∑ j : Fin 2,‖ContinuousMap.toLp 2 (TorusL2.haar 4) ℂ (ComplexTorus.periodize hc hs (g j))‖^2 :=
  periodize_gradient_energy hc hs u g hw
