module

public import ANNS.ChapterIII.SeriesWedge
public import ANNS.ChapterIII.RestrictionIndependent

/-! # ANNS III.2.100. A pluriharmonic change of potential preserves the wedge. -/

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


namespace Series

variable (P : Series p n)

open Hypersurface PotentialCurrent

theorem transferred (hf : P.Inside U) (ha : P.Admissible v) (hr : P.L1 r)
    (he : EqOn u (v + Plane.ofReal r) U) : P.Admissible u := by
  have hu i := (P.sheet i).transferred (hf.maps i) (ha.piece i) (hr.piece i) he
  refine ⟨hu,Summable.of_nonneg_of_le (fun i => (P.sheet i).volumeTerm_nonneg _)
    (fun i => ?_) (ha.summable.add hr.summable)⟩
  let Q := P.sheet i
  change Q.volumeTerm (realValue u) ≤ Q.volumeTerm (realValue v) + Q.volumeTerm r
  have h₁ := Q.volumeTerm_integrable (ha.piece i).integrable
  have h₂ := Q.volumeTerm_integrable (hr.piece i)
  rw [Piece.volumeTerm,Piece.volumeTerm,Piece.volumeTerm,← integral_add h₁ h₂]
  apply integral_mono_ae (Q.volumeTerm_integrable (hu i).integrable) (h₁.add h₂)
  filter_upwards [(ha.piece i).finite,ae_restrict_mem Q.compact.measurableSet] with z hz hm
  by_cases h : J (Q.L z) = 0
  · simp [h]
  rw [Piece.real_eq he (hf.maps i hm) (hz h),Pi.add_apply,← add_mul,← mul_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_add_le _ _)
    (abs_nonneg _)) (J_nonneg _)

theorem change_weight (hf : P.Inside U) (ha : P.Admissible v) (hr : P.L1 r)
    (he : EqOn u (v + Plane.ofReal r) U) (hu : P.Admissible u) :
    P.weighted Ω (P.mass hu) = P.weighted Ω (P.mass ha) + P.weighted Ω hr := by
  apply action_ext
  intro φ a
  rw [map_add,weighted_action,weighted_action,weighted_action,LinearMap.add_apply,
    functional_apply,functional_apply,functional_apply,← (P.summable (P.mass ha) _).tsum_add (P.summable hr _)]
  exact tsum_congr fun i ↦ (P.sheet i).shift_add (hf.maps i) (ha.piece i) (hr.piece i) he (hu.piece i) _

theorem shift (hs : Stokes (P.functional Ω P.one)) (hi : Ω ≤ U)
    (hf : P.Inside U) (ha : P.Admissible v) (he : Shift U u v) :
    ∃ hu : P.Admissible u,P.wedge Ω hu = P.wedge Ω ha := by
  obtain ⟨r,hr,he⟩ := he
  have hc : ContDiffOn ℝ ∞ r U := Complex.reCLM.contDiff.comp_contDiffOn (hr.smooth U.isOpen)
  have hm := P.smooth_mass hf hc.continuousOn
  have hu := P.transferred hf ha hm he
  refine ⟨hu,?_⟩
  have hz := P.pluri_zero hs hm (hc.mono hi) (fun y hy ↦ hr y (hi hy))
  rw [wedge,P.change_weight hf ha hm he hu,Frame.dd,map_add,map_add,smul_add]
  change P.wedge Ω ha + Frame.dd (P.weighted Ω hm) = _
  rw [hz,add_zero]

theorem independent (hs : Stokes (P.functional Ω P.one)) (hi : Ω ≤ U)
    (hf : P.Inside U) (ha : P.Admissible v)
    (hu : Potential U u) (hv : Potential U v) (he : current U u = current U v) :
    ∃ hb : P.Admissible u,P.wedge Ω hb = P.wedge Ω ha :=
  P.shift hs hi hf ha ((current_eq hu hv).mp he)

end Series

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
