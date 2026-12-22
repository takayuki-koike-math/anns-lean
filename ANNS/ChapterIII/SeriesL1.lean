module

public import ANNS.ChapterIII.SeriesLimit

/-! # ANNS III.2.100. Genuine L¹ convergence for induced volume up to the singular set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}


variable {G : ℕ → H n → ℝ}

namespace Piece

variable (Q : Piece p n)

theorem difference (h : Descent U u G) (hf : MapsTo Q.F Q.box U) (ha : Q.Admissible u)
    (j : ℕ) : Q.L1 (G j - realValue u) := by
  apply (Integrable.sub (Q.smooth_mass h hf j) ha.integrable).congr
  filter_upwards with z
  rw [Pi.sub_apply,mass,mass,mass,Pi.sub_apply,sub_mul]

theorem decay (h : Descent U u G) (hf : MapsTo Q.F Q.box U) (ha : Q.Admissible u) :
    Tendsto (fun j => Q.volumeTerm (G j - realValue u)) atTop (𝓝 0) ∧
    ∀ j,Q.volumeTerm (G j - realValue u) ≤ Q.volumeTerm (G 0 - realValue u) := by
  let F (j : ℕ) (z : Model p) := |Q.w z| * |(G j - realValue u) (Q.F z)| * J (Q.L z)
  have hi (j : ℕ) : IntegrableOn (F j) Q.box volume :=
    Q.volumeTerm_integrable (Q.difference h hf ha j)
  have hb (j : ℕ) : F j ≤ᵐ[volume.restrict Q.box] F 0 := by
    filter_upwards [ha.finite,ae_restrict_mem Q.compact.measurableSet] with z hz hm
    by_cases he : J (Q.L z) = 0
    · simp [F,he]
    apply mul_le_mul_of_nonneg_right _ (J_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [Pi.sub_apply,Pi.sub_apply,abs_of_nonneg (sub_nonneg.mpr (h.lower (hf hm) (hz he) j)),
      abs_of_nonneg (sub_nonneg.mpr (h.lower (hf hm) (hz he) 0))]
    exact sub_le_sub (h.anti _ (hf hm) (Nat.zero_le j)) le_rfl
  refine ⟨?_,fun j => integral_mono_ae (hi j) (hi 0) (hb j)⟩
  have ht : ∀ᵐ z ∂volume.restrict Q.box,Tendsto (fun j => F j z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ha.finite,ae_restrict_mem Q.compact.measurableSet] with z hz hm
    by_cases he : J (Q.L z) = 0
    · simp [F,he]
    simpa only [F,Pi.sub_apply,sub_self,abs_zero,mul_zero,zero_mul] using
      ((((h.limit (hf hm) (hz he)).sub_const (realValue u (Q.F z))).abs).const_mul |Q.w z|).mul_const (J (Q.L z))
  have hn (j : ℕ) : ∀ᵐ z ∂volume.restrict Q.box, ‖F j z‖ ≤ F 0 z := by
    filter_upwards [hb j] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ F j z from mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (J_nonneg _))]
    exact hz
  simpa only [integral_zero,volumeTerm,F] using tendsto_integral_of_dominated_convergence (F 0)
    (fun j => (hi j).aestronglyMeasurable) (hi 0) hn ht

end Piece

namespace Series

variable (P : Series p n)

/-- Convergence in L¹ for the full family, including all chart pieces. -/
theorem L1_convergence (h : Descent U u G) (hf : P.Inside U) (ha : P.Admissible u) :
    Tendsto (fun j => ∑' i,(P.sheet i).volumeTerm (G j - realValue u)) atTop (𝓝 0) := by
  have hD i := (P.sheet i).decay h (hf.maps i) (ha.piece i)
  have hm := P.smooth_mass hf (h.differentiable 0).continuousOn
  have hs : Summable (fun i => (P.sheet i).volumeTerm (G 0 - realValue u)) := by
    refine Summable.of_nonneg_of_le (fun i => (P.sheet i).volumeTerm_nonneg _) (fun i => ?_)
      (hm.summable.add ha.summable)
    let Q := P.sheet i
    have h₁ := Q.volumeTerm_integrable (hm.piece i)
    have h₂ := Q.volumeTerm_integrable (ha.piece i).integrable
    rw [Piece.volumeTerm,Piece.volumeTerm,Piece.volumeTerm,← integral_add h₁ h₂]
    apply integral_mono_ae (Q.volumeTerm_integrable (Q.difference h (hf.maps i) (ha.piece i) 0))
      (h₁.add h₂)
    filter_upwards with z
    simp only [Pi.sub_apply,Pi.add_apply,← add_mul,← mul_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sub _ _)
      (abs_nonneg _)) (J_nonneg _)
  have he : (0 : ℝ) = ∑' _i : P.ι,(0:ℝ) := tsum_zero.symm
  rw [he]
  apply tendsto_tsum_of_dominated_convergence hs (fun i => (hD i).1)
  exact Eventually.of_forall fun j i => by
    rw [Real.norm_eq_abs,abs_of_nonneg ((P.sheet i).volumeTerm_nonneg _)]
    exact (hD i).2 j

end Series

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
