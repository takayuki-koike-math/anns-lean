module

public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # ANNS v1.2, III.3.27. Finite zero set and its natural multiplicities on K -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open MeromorphicOn
open scoped ENat

variable {K : Set ℂ} {F : ℂ → ℂ} {x : ℂ}

theorem multiplicity_pos (ha : AnalyticAt ℂ F x) (hn : analyticOrderAt F x ≠ ⊤)
    (hx : F x = 0) : 0 < analyticOrderNatAt F x := by
  apply Nat.pos_of_ne_zero
  intro he
  apply (analyticOrderAt_ne_zero.mpr ⟨ha,hx⟩)
  rw [← Nat.cast_analyticOrderNatAt hn,he,Nat.cast_zero]

theorem finite_zeros (hk : IsCompact K) (ha : AnalyticOnNhd ℂ F K)
    (hn : ∀ x ∈ K, analyticOrderAt F x ≠ ⊤) :
    {x ∈ K | F x = 0}.Finite := by
  apply ((divisor F K).finiteSupport hk).subset
  rintro x ⟨hx,hz⟩
  have hp := multiplicity_pos (ha x hx) (hn x hx) hz
  change divisor F K x ≠ 0
  rw [ha.divisor_apply hx,← Nat.cast_analyticOrderNatAt (hn x hx)]
  simpa using (show (analyticOrderNatAt F x : ℤ) ≠ 0 by exact_mod_cast hp.ne')

end ANNS.ChapterIII.Dynamics.Perez.Periodic
