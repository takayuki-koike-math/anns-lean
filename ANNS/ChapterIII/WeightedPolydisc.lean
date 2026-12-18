module

public import ANNS.ChapterIII.SingleWeightTest
public import ANNS.ChapterIII.PolydiscSuffices

/-! # ANNS III.2.63. The product logarithmic weight and the necessary and sufficient coordinate orders -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

variable {z : ι → ℂ} {γ : ι → ℝ} {φ : (ι → ℂ) → EReal} {u : (ι → ℂ) → ℂ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder

theorem necessary_product (hγ : ∀ i, 0 ≤ γ i) (hu : AnalyticAt ℂ u 0)
    (hr : 0 < r) (hi : IntegrableOn (prodWeight γ u) (ball 0 r)) :
    Orders γ u hu := by
  intro j
  by_cases he : emultiplicity (axis j) (germ u hu) = ⊤
  · rw [he]; exact le_top
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp he
  rw [← hk,Nat.cast_le]
  obtain ⟨g,hg,he,hn⟩ := exact_coordinate hu hk.symm
  obtain ⟨z,⟨hz,hz'⟩,h1,h2,h3,h4⟩ := (hn.and_eventually
    ((eventually_mem_set.mpr (ball_mem_nhds (0 : ι → ℂ) hr)).and
      ((eventually_mem_set.mpr (ball_mem_nhds 0 zero_lt_one)).and
        (he.eventually_nhds.and hg.eventually_analyticAt)))).exists
  have hp : 0 < ‖g z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz') _
  obtain ⟨C,hC,hb⟩ := exists_between hp
  refine tube_test (g := g) hγ hi hz ?_ hC
  have hd : ∀ᶠ y in 𝓝 z, C < ‖g y‖ ^ 2 :=
    (h4.continuousAt.tendsto.norm.pow 2).eventually (lt_mem_nhds hb)
  filter_upwards [isOpen_ball.mem_nhds h1,isOpen_ball.mem_nhds h2,h3,hd] with y hy hy' hf hc
  exact ⟨hy,hy',hf,hc.le⟩

theorem product_small (hγ : ∀ i, 0 ≤ γ i) (hu : AnalyticAt ℂ u 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn (prodWeight γ u) (ball 0 r) ↔ Orders γ u hu := by
  by_cases ho : Orders γ u hu
  · exact (sufficient_product hγ hu ho).mono fun _ h ↦ iff_of_true h ho
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact iff_of_false (fun hi ↦ ho (necessary_product hγ hu hr hi)) ho

/-- Appendix p. 901, first criterion. We use the sup metric here, so each
ball is exactly a product of discs. Nonnegative exponents are allowed. -/
theorem mini_exercise_2_63_i (hγ : ∀ i, 0 ≤ γ i) (hu : AnalyticAt ℂ u 0)
    (hb : BoundedOff φ (prodLog γ) offPlanes) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in univ.pi (fun _ : ι ↦ ball (0 : ℂ) r), density u φ v) < ⊤ ↔
      ∀ j, (⌊γ j⌋₊ : ℕ∞) ≤ emultiplicity (axis j) (germ u hu) := by
  filter_upwards [product_compare hu hb,product_small hγ hu,self_mem_nhdsWithin] with r h₁ h₂ hr
  rw [← polydisc hr]
  exact h₁.trans h₂

end ANNS.ChapterIII.WeightedIntegral
