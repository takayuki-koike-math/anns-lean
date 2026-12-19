module

public import ANNS.ChapterIII.SmoothDescent

/-! # ANNS III.2.100. Local L¹ convergence including the singular set by dominated convergence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

namespace Piece

variable (P : Piece p n)

variable {G : ℕ → H n → ℝ}

theorem smooth_mass (h : Descent U u G) (hf : MapsTo P.F P.box U) (j : ℕ) :
    P.L1 (G j) := P.of_continuous (h.differentiable j).continuousOn hf

theorem mass_limit (h : Descent U u G) (hf : MapsTo P.F P.box U) (ha : P.Admissible u) :
    ∀ᵐ z ∂MeasureTheory.volume.restrict P.box,
    Tendsto (fun j ↦ P.mass (G j) z) atTop (𝓝 (P.mass (realValue u) z)) := by
  filter_upwards [ha.finite,ae_restrict_mem P.compact.measurableSet] with z hz hm
  by_cases he : J (P.L z) = 0
  · simp [mass,he]
  exact (h.limit (hf hm) (hz he)).mul_const _

theorem L1_convergence (h : Descent U u G) (hf : MapsTo P.F P.box U) (ha : P.Admissible u) :
    Tendsto (fun j ↦ ∫ z in P.box, |G j (P.F z) - realValue u (P.F z)| * J (P.L z))
      atTop (𝓝 0) := by
  have he (j : ℕ) (z : Model p) :
      |G j (P.F z) - realValue u (P.F z)| * J (P.L z) =
        ‖P.mass (G j) z - P.mass (realValue u) z‖ := by
    rw [Real.norm_eq_abs,mass,mass,← sub_mul,abs_mul,abs_of_nonneg (J_nonneg _)]
  have hi (j : ℕ) : IntegrableOn (fun z ↦ P.mass (G j) z - P.mass (realValue u) z)
      P.box MeasureTheory.volume :=
    Integrable.sub (P.smooth_mass h hf j) ha.integrable
  simp_rw [he]
  have hw : (0:ℝ) = ∫ _ in P.box,(0:ℝ) := by simp
  rw [hw]
  apply tendsto_integral_of_dominated_convergence
    (fun z ↦ P.mass (G 0) z - P.mass (realValue u) z)
  · exact fun j ↦ (hi j).norm.aestronglyMeasurable
  · exact hi 0
  · intro j
    filter_upwards [ha.finite,ae_restrict_mem P.compact.measurableSet] with z hz hm
    by_cases hh : J (P.L z) = 0
    · simp [mass,hh]
    unfold mass
    rw [norm_norm,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (h.lower (hf hm) (hz hh) j) (J_nonneg _)))]
    exact sub_le_sub (mul_le_mul_of_nonneg_right
      (h.anti _ (hf hm) (Nat.zero_le j)) (J_nonneg _)) le_rfl
  filter_upwards [P.mass_limit h hf ha] with z hz
  simpa using (hz.sub_const (P.mass (realValue u) z)).norm

end Piece

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
