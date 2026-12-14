import ANNS.ChapterI.WirtingerMollifierEnergy

/-! One concrete normalized bump sequence, with no kernel hypotheses left
to supply. The same smooth convolutions satisfy L2 graph convergence and
the d-bar energy identity. This example precedes periodic descent. -/

noncomputable section
open MeasureTheory Filter Topology ANNS
open scoped SchwartzMap Laplacian

variable {f : WeakWirtinger.Space 2 → ℂ} (hf : MemLp f 2 volume) (hk : HasCompactSupport f)

example (k : ℕ) (x : WeakWirtinger.Space 2) :
    ConcreteMollifiers.sequence _ volume hf hk k x=
      ∫ y,ConcreteMollifiers.kernel (WeakWirtinger.Space 2) volume k y • f (x-y) :=
  ConcreteMollifiers.sequence_apply _ volume hf hk k x

example (g : Fin 2 → Lp ℂ 2 (volume : Measure (WeakWirtinger.Space 2)))
    (hg : ∀ j,(hf.toLp f,g j) ∈ (WeakWirtinger.dbar j).graph) :
    Tendsto (fun k ↦ ((ConcreteMollifiers.sequence _ volume hf hk k).toLp 2 volume,
      fun j ↦ (WirtingerMollifiers.derivative j (ConcreteMollifiers.sequence _ volume hf hk k)).toLp 2 volume))
      atTop (𝓝 (hf.toLp f,g)) := WirtingerMollifiers.concrete_dbar_tendsto hf hk g hg

example (k : ℕ) :
    inner ℂ ((-Δ (ConcreteMollifiers.sequence _ volume hf hk k)).toLp 2 volume)
      ((ConcreteMollifiers.sequence _ volume hf hk k).toLp 2 volume)=
      (4 : ℂ)*∑ j : Fin 2,((‖(WirtingerMollifiers.derivative j
        (ConcreteMollifiers.sequence _ volume hf hk k)).toLp 2 volume‖^2 : ℝ) : ℂ) :=
  WirtingerMollifiers.concrete_energy hf hk k
