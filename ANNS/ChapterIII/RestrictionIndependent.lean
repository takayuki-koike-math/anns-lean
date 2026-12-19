module

public import ANNS.ChapterIII.WeightedShift
public import ANNS.ChapterIII.WedgeLimit

/-! # ANNS III.2.100. The restriction is independent of the original plurisubharmonic potential, even at poles -/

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

namespace Family

variable (P : Family p n)

open Hypersurface PotentialCurrent

theorem change_weight (hf : P.Inside U) (ha : P.Admissible v) (hr : P.L1 r)
    (he : EqOn u (v + Plane.ofReal r) U) (hu : P.Admissible u) :
    P.weighted Ω (P.mass hu) = P.weighted Ω (P.mass ha) + P.weighted Ω hr := by
  apply action_ext
  intro φ a
  rw [map_add,weighted_action,weighted_action,weighted_action,LinearMap.add_apply,
    functional_apply,functional_apply,functional_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (P.sheet i).shift_add (hf i) (ha i) (hr i) he (hu i) _

theorem shift (hs : Stokes (P.functional Ω P.one)) (hi : Ω ≤ U)
    (hf : P.Inside U) (ha : P.Admissible v) (he : Shift U u v) :
    ∃ hu : P.Admissible u,P.wedge Ω hu = P.wedge Ω ha := by
  obtain ⟨r,hr,he⟩ := he
  have hc : ContDiffOn ℝ ∞ r U := Complex.reCLM.contDiff.comp_contDiffOn (hr.smooth U.isOpen)
  have hm := P.smooth_mass hf hc.continuousOn
  have hu : P.Admissible u := fun i ↦
    (P.sheet i).transferred (hf i) (ha i) (hm i) he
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

end Family

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
