import ANNS.ChapterI.GeneralPeriodicMollifiers
import ANNS.ChapterI.ComplexTorusLattice

/-! The complex two-dimensional torus uses four real period-one circles.
The weak derivative condition is on the actual locally L2 periodic lifts.
The approximants below are actual smooth convolutions, not abstract classes.
-/

noncomputable section
open Set Function Filter MeasureTheory Topology ANNS
open scoped ContDiff

example (u g : TorusL2.Space 4) (j : Fin 2)
    (hw : LocalWeakWirtinger.HasDbarOn univ
      (ComplexTorus.lift (n := 2) (u : _ → ℂ)) (ComplexTorus.lift (n := 2) (g : _ → ℂ)) j)
    (k : ℕ) :
    LocalConvolution.dbar j (ComplexTorus.lift (n := 2) (TorusL2.smoothSequence 4 u k))=
      ComplexTorus.lift (n := 2) (TorusL2.smoothSequence 4 g k) :=
  ComplexTorus.smoothSequence_dbar (n := 2) u g j hw k

example {K : Set (WeakWirtinger.Space 2)} (hK : IsCompact K) (u : TorusL2.Space 4) :
    Tendsto (fun k ↦ ComplexTorus.compactLift hK
      (ContinuousMap.toLp 2 (TorusL2.haar 4) ℂ (TorusL2.smoothSequence 4 u k)))
      atTop (𝓝 (ComplexTorus.compactLift hK u)) :=
  ComplexTorus.smoothSequence_compact_tendsto (n := 2) hK u

example (u : TorusL2.Space 4) (k : ℕ) (a b : Fin 2 → ℤ) (x : WeakWirtinger.Space 2) :
    ComplexTorus.lift (n := 2) (TorusL2.smoothSequence 4 u k) (x+ComplexTorus.latticeVector a b)=
      ComplexTorus.lift (n := 2) (TorusL2.smoothSequence 4 u k) x :=
  ComplexTorus.lift_periodic (n := 2) _ a b x

/- The original exercise permits an arbitrary normalized compact smooth kernel.
Here the family is already rescaled; the radius tends to zero. -/
example (θ : ℕ → WeakWirtinger.Space 2 → ℝ)
    (hc : ∀ k,ContDiff ℝ ∞ (θ k)) (hs : ∀ k,HasCompactSupport (θ k))
    (hn : ∀ k x,0 ≤ θ k x) (hm : ∀ k,∫ x,θ k x=1)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ k x,θ k x ≠ 0 → ‖x‖ ≤ r k) (u : TorusL2.Space 4) :
    Tendsto (fun k ↦ ContinuousMap.toLp 2 (TorusL2.haar 4) ℂ
      (ComplexTorus.periodize (hc k) (hs k) u)) atTop (𝓝 u) :=
  ComplexTorus.periodize_tendsto (n := 2) θ hc hs hn hm atTop r hr hb u
