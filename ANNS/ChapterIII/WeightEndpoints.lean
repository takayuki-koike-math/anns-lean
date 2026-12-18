module

public import ANNS.ChapterIII.WeightedBall
public import ANNS.ChapterIII.WeightedPolydisc

/-! # ANNS III.2.63. Sharp inequalities for monomials and divergence at the two endpoints -/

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

theorem exact_log {E : Type} [NormedAddCommGroup E] (L : E → ℝ) (good : E → Prop) :
    BoundedOff (fun v ↦ ↑(L v)) L good :=
  ⟨0,Eventually.of_forall fun v _ ↦ ⟨L v,rfl,by simp⟩⟩

def productMono (α : ι → ℕ) (z : ι → ℂ) := ∏ j, z j ^ α j

theorem product_monomial (α : ι → ℕ) (hγ : ∀ i, 0 ≤ γ i)
    (hb : BoundedOff φ (prodLog γ) offPlanes) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in univ.pi (fun _ : ι ↦ ball (0 : ℂ) r),
      density (productMono α) φ v) < ⊤ ↔ ∀ j, γ j < (α j : ℝ) + 1 := by
  have hu : AnalyticAt ℂ (productMono α) 0 :=
    Finset.analyticAt_fun_prod (f := fun j (z : ι → ℂ) ↦ z j ^ α j) _ fun j _ ↦
      ((ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).fun_pow _
  have he : germ _ hu = monomial α := Subtype.ext (monomial_germ α).symm
  filter_upwards [mini_exercise_2_63_i hγ hu hb] with r hr
  rw [hr,he]
  refine forall_congr' fun j ↦ ?_
  rw [monomial_exponent,Nat.cast_le,← Nat.lt_succ_iff,Nat.floor_lt (hγ j),Nat.cast_succ]

theorem product_endpoint (α : ι → ℕ) (hγ : ∀ i, 0 ≤ γ i)
    (hb : BoundedOff φ (prodLog γ) offPlanes) (j : ι) (hj : γ j = (α j : ℝ) + 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in univ.pi (fun _ : ι ↦ ball (0 : ℂ) r),
      density (productMono α) φ v) = ⊤ := by
  filter_upwards [product_monomial α hγ hb] with r hr
  exact not_lt_top_iff.mp fun h ↦ (hr.mp h j).ne hj

variable [Nonempty ι] {ψ : W ι → EReal}

theorem ball_monomial (α : ι → ℕ) (ha : 0 ≤ a)
    (hb : BoundedOff ψ (ballLog a) (fun v ↦ v ≠ 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in ball 0 r, density (mono α) ψ v) < ⊤ ↔
      a < ((∑ j, α j : ℕ) : ℝ) + Fintype.card ι := by
  have hf : AnalyticAt ℂ (mono α) 0 :=
    Finset.analyticAt_fun_prod (f := fun j (z : W ι) ↦ z j ^ α j) _ fun j _ ↦
      (param_analytic j).fun_pow _
  have he : ofFun _ hf = monomial α := Subtype.ext (monomial_germ α).symm
  filter_upwards [ball_point_order ha hb hf] with r hr
  rw [hr,he,monomial_order,Nat.cast_le,threshold_le ha]

theorem ball_endpoint (α : ι → ℕ) (he : a = ((∑ j, α j : ℕ) : ℝ) + Fintype.card ι)
    (hb : BoundedOff ψ (ballLog a) (fun v ↦ v ≠ 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in ball 0 r, density (mono α) ψ v) = ⊤ := by
  have ha : 0 ≤ a := by rw [he]; positivity
  filter_upwards [ball_monomial α ha hb] with r hr
  exact not_lt_top_iff.mp fun h ↦ (hr.mp h).ne he

end ANNS.ChapterIII.WeightedIntegral
