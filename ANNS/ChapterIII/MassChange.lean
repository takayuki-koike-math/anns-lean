module

public import ANNS.ChapterIII.PulledVolume

/-! # ANNS III.2.100. Integrability transports by testing the old order-zero current against one cutoff times the new volume form -/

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

open ANNS.ChapterIII.Jacobian Plurisubharmonic.Representation

variable {F B : H n → H n} {P Q : Piece p n}

theorem Piece.Admissible.change (ha : P.Admissible u)
    (h : Biholomorphic F B U V) (hm : MapsTo P.F P.box U)
    (hb : Q.box = P.box) (hw : ∀ z ∈ P.box,P.w z = 1)
    (hd : ∀ z ∈ P.box,Q.L z = (fderiv ℂ F (P.F z)).comp (P.L z))
    (he : ∀ z ∈ P.box,v (Q.F z) = u (P.F z)) :
    Q.Admissible v := by
  have hK := P.compact.image_of_continuousOn
    (h.forward.continuousOn.comp P.point hm)
  obtain ⟨φ,_,hφ⟩ := bump (Ω := V) hK ((h.map.comp hm).image_subset)
  let η := pullTest h (complexify V φ ⊗ₜ[ℂ] traceForm p n)
  constructor
  · rw [hb]
    filter_upwards [ae_restrict_mem P.compact.measurableSet,ha.finite] with z hz he'
    rw [he z hz,hd z hz]
    exact fun hn ↦ he' (fun hz' ↦ hn (gram_zero_comp _ _ hz'))
  unfold Piece.L1
  rw [hb]
  have hi := P.integrable_test ha.integrable η
  apply (hi.integrable.re).congr
  filter_upwards [ae_restrict_mem P.compact.measurableSet] with z hz
  have hp : complexify V φ (F (P.F z)) = 1 := by
    rw [complexify_eval,hφ (F (P.F z)) ⟨z,hz,rfl⟩,Complex.ofReal_one]
  change (P.atPoint (realValue u) η z).re = realValue v (Q.F z) * J (Q.L z)
  have hr : realValue v (Q.F z) = realValue u (P.F z) := by
    simp only [realValue,he z hz]
  rw [Piece.atPoint,hw z hz,Complex.ofReal_one,one_mul,hr,hd z hz]
  dsimp only [η]
  rw [sample_gram h (hm hz) _ _ hp,← Complex.ofReal_mul,Complex.ofReal_re]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
