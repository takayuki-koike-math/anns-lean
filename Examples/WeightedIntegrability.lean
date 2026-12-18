import ANNS.ChapterIII.WeightedIntegrability

noncomputable section

open Filter Set Metric MeasureTheory
open ANNS.ChapterIII Hardy WeightedIntegral VanishingOrder Oka.HolGerm
open scoped Topology ENat ENNReal Weierstrass

variable {ι : Type} [Fintype ι] [Nonempty ι]

example {u : (ι → ℂ) → ℂ} {γ : ι → ℝ} {φ : (ι → ℂ) → EReal}
    (hγ : ∀ j, 0 < γ j) (hu : AnalyticAt ℂ u 0) (hφ : BoundedOff φ (prodLog γ) offPlanes) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in univ.pi (fun _ : ι ↦ ball (0 : ℂ) r), density u φ v) < ⊤ ↔
      ∀ j, (⌊γ j⌋₊ : ℕ∞) ≤ emultiplicity (axis j) (germ u hu) :=
  mini_exercise_2_63_i (fun j ↦ (hγ j).le) hu hφ

example {f : W ι → ℂ} {a : ℝ} {ψ : W ι → EReal}
    (ha : 0 ≤ a) (hf : AnalyticAt ℂ f 0) (hψ : BoundedOff ψ (ballLog a) (fun v ↦ v ≠ 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in ball 0 r, density f ψ v) < ⊤ ↔
      ofFun f hf ∈ Oka.Grauert.Cut.maximal (W ι) ^ (⌊a⌋₊ + 1 - Fintype.card ι) :=
  mini_exercise_2_63_ii ha hψ hf

-- At a = 2+3+2 even an exact radial weight gives an infinite integral.
example :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in ball 0 r,
      density (mono ![2,3]) (fun v ↦ ↑(ballLog 7 v)) v) = ⊤ :=
  ball_endpoint ![2,3] (a := 7) (by norm_num [Fin.sum_univ_two]) (exact_log _ _)
