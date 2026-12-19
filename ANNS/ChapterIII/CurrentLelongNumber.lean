module

public import ANNS.ChapterIII.CurrentGermPotential

/-! # ANNS III.2.102. Lelong numbers of (1,1) currents given only near the point, and ν(ddᶜu)=ν(u) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}


open LelongNumber
variable {S T : CoeffCurrent Ω}

open ComplexGeometry.AnalyticGeometry.Integration.Lelong (ddc)

/-- Used at points with `HasAt`. At such points the set in the supremum is a singleton. -/
def lelong (S : CoeffCurrent Ω) (x : H n) :=
  sSup {t : ℝ | ∃ u, HasAt S u x ∧ t = 2 * Real.pi * number u x}

theorem HasAt.lelong_eq (hs : HasAt S u x) :
    lelong S x = 2 * Real.pi * number u x := by
  have he : {t : ℝ | ∃ v, HasAt S v x ∧ t = 2 * Real.pi * number v x} =
      {2 * Real.pi * number u x} := by
    ext t
    refine ⟨?_,fun ht ↦ ⟨u,hs,ht⟩⟩
    rintro ⟨v,hv,rfl⟩
    rw [hv.invariant hs]
    rfl
  rw [lelong,he,csSup_singleton]

theorem HasPotential.lelong_eq (hs : HasPotential S u) (hx : x ∈ Ω) :
    lelong S x = 2 * Real.pi * number u x :=
  (hs.atPoint hx).lelong_eq

theorem HasAt.restrict (hs : HasAt S u x) (hi : V ≤ Ω) (hx : x ∈ V) :
    HasAt (PotentialCurrent.restrict hi S) u x := by
  obtain ⟨U,hU,hx',hu,he⟩ := hs
  refine ⟨V ⊓ U,inf_le_left,⟨hx,hx'⟩,hu.mono inf_le_right,?_⟩
  rw [← restrict_current inf_le_right hu,← he,restrict_trans,restrict_trans]

theorem restrict_lelong (hs : HasAt S u x) (hi : V ≤ Ω) (hx : x ∈ V) :
    lelong (restrict hi S) x = lelong S x := by
  rw [hs.lelong_eq,(hs.restrict hi hx).lelong_eq]

variable [NeZero n]

theorem HasAt.nonneg (hs : HasAt S u x) : 0 ≤ lelong S x := by
  rw [hs.lelong_eq]
  exact mul_nonneg (by positivity) hs.valid.nonneg

theorem HasAt.upper (hs : HasAt S u x) : UpperSemicontinuousAt (lelong S) x := by
  intro b hb
  rw [hs.lelong_eq] at hb
  have hp : 0 < 2 * Real.pi := by positivity
  filter_upwards [hs.near,LelongNumber.upper hs.valid _ ((lt_div_iff₀' hp).mpr hb)]
    with y hy ht
  rw [hy.lelong_eq]
  exact (lt_div_iff₀' hp).mp ht

theorem lelong_ddc (hu : Potential Ω u) (hx : x ∈ Ω) :
    lelong (ddc (regular MeasureTheory.volume Ω (lift (realValue u)))) x = number u x := by
  have hv : HasPotential (ddc (regular MeasureTheory.volume Ω (lift (realValue u))))
      (scale factor ∘ u) := ⟨hu.scaled factor_pos,ddc_potential hu⟩
  rw [hv.lelong_eq hx,LelongNumber.scaled (hu.valid hx) factor_pos,factor,
    mul_inv_cancel_left₀ (by positivity)]

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
