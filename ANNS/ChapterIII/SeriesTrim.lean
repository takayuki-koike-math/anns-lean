module

public import ANNS.ChapterIII.SeriesCurrent
public import ANNS.ChapterIII.TrimWeightedFamily

/-! # ANNS III.2.100. Restriction to smaller closed sets and to open test regions. -/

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


variable {D : Set (H n)}

theorem trim_sums (hc : IsClosed D) (hg : P.L1 g) :
    Summable fun i => ((P.sheet i).trim hc).volumeTerm g := by
  refine Summable.of_nonneg_of_le (fun i => ((P.sheet i).trim hc).volumeTerm_nonneg _)
    (fun i => ?_) hg.summable
  let Q := P.sheet i
  change (∫ z in Q.box ∩ Q.F ⁻¹' D, |Q.w z| * |g (Q.F z)| * J (Q.L z)) ≤ Q.volumeTerm g
  exact setIntegral_mono_set (Q.volumeTerm_integrable (hg.piece i))
    (Eventually.of_forall fun _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (J_nonneg _)) (Eventually.of_forall fun _ hz => hz.1)

def trim (hc : IsClosed D) : Series p n :=
  ⟨P.ι,fun i => (P.sheet i).trim hc,P.trim_sums hc P.one⟩

theorem trim_admissible (hc : IsClosed D) (ha : P.Admissible u) :
    (P.trim hc).Admissible u :=
  ⟨fun i => (P.sheet i).trim_admissible hc (ha.piece i),P.trim_sums hc (P.mass ha)⟩

theorem trim_mass (hc : IsClosed D) (hg : P.L1 g) : (P.trim hc).L1 g :=
  ⟨fun i => (P.sheet i).trim_mass hc (hg.piece i),P.trim_sums hc hg⟩

theorem trim_inside (hc : IsCompact D) (hs : D ⊆ V) : (P.trim hc.isClosed).Inside V :=
  ⟨D,hc,hs,fun _ _ hz => hz.2⟩

theorem trim_integral (hi : Ω ≤ U) (hc : IsClosed D) (hs : (Ω : Set (H n)) ⊆ D)
    (hg : P.L1 g) (η : Field (Test Ω) n) :
    P.functional U hg (push hi η) = (P.trim hc).functional Ω (P.trim_mass hc hg) η := by
  rw [functional_apply,functional_apply]
  exact tsum_congr fun i ↦ (P.sheet i).trim_integral hi hc hs (hg.piece i) η

theorem trim_weighted (hi : Ω ≤ U) (hc : IsClosed D) (hs : (Ω : Set (H n)) ⊆ D)
    (hg : P.L1 g) :
    PotentialCurrent.restrict hi (P.weighted U hg) =
      (P.trim hc).weighted Ω (P.trim_mass hc hg) := by
  apply action_ext
  intro φ w
  rw [restrict_action,weighted_action,weighted_action,P.trim_integral hi hc hs]

end Series

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
