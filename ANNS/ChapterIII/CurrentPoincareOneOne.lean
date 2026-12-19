module

public import ANNS.ChapterIII.PoincareOneOne

/-! # ANNS III.2.118. Removing the smooth (2,0) obstruction to a distributional d-primitive -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent WithFrame Connection
open TensorProduct

namespace Potentials

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2100000

variable {w : Field (Current Ω) n}

theorem pure_obstruction (ht : w ∈ forms (Current Ω) n 1 0)
    (hc : onCurrents Ω .hol (onCurrents Ω .anti w) = 0) :
    ∃ z ∈ degree Ω 2 0, d (direction Ω) z = 0 ∧ asCurrent Ω z = onCurrents Ω .hol w := by
  obtain ⟨hp,_,ha⟩ := double_complex (current_comm Ω) w
  rw [hc,zero_add] at ha
  obtain ⟨z,⟨hz,_,he⟩,_⟩ := closed_is_smooth (hol_shift _ ht) ha
  refine ⟨z,hz,?_,he⟩
  apply asCurrent_injective
  rw [← asCurrent_d,he,map_zero]
  exact (congrArg₂ (· + ·) hp ha).trans (zero_add _)

private theorem cancel_mixed {M : Type} [AddCommGroup M] (a b : M) :
    b = (a + b) + -a := by abel

theorem correction (h : StarConvex ℝ x (Ω : Set (H n))) (ht : w ∈ forms (Current Ω) n 1 0)
    (hc : onCurrents Ω .hol (onCurrents Ω .anti w) = 0) :
    ∃ u ∈ forms (Current Ω) n 1 0, ∃ v ∈ forms (Current Ω) n 0 1,
      onCurrents Ω .anti w = d (currentDirection Ω) (u + v) := by
  obtain ⟨z,hz,hd,he⟩ := pure_obstruction ht hc
  obtain ⟨u,hu,v,hv,eq⟩ := smooth_primitive h (total_mem hz rfl) hd
  refine ⟨w + asCurrent Ω (-u),Submodule.add_mem _ ht (asCurrent_type ((degree Ω 1 0).neg_mem hu)),
    asCurrent Ω (-v),asCurrent_type ((degree Ω 0 1).neg_mem hv),?_⟩
  rw [add_assoc,← map_add,← neg_add,map_add,asCurrent_d,map_neg,← eq,map_neg,he]
  change _ = (onCurrents Ω .hol w + onCurrents Ω .anti w) + -onCurrents Ω .hol w
  exact cancel_mixed (onCurrents Ω .hol w) (onCurrents Ω .anti w)

theorem primitive_current (hx : x ∈ Ω) (ht : w ∈ forms (Current Ω) n 1 1)
    (hc : d (currentDirection Ω) w = 0) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ h : V ≤ Ω,
      ∃ u ∈ forms (Current V) n 1 0, ∃ v ∈ forms (Current V) n 0 1,
        restrict h w = d (currentDirection V) (u + v) := by
  obtain ⟨h₁,h₂⟩ := split_closed _ ht hc
  obtain ⟨U,hxU,k,solve⟩ := current_local_exact hx
  obtain ⟨u,hu,eu⟩ := solve (q := 0) w ht h₂
  obtain ⟨V,hxV,i,hs⟩ := neighbourhood hxU
  have e : onCurrents V .anti (restrict i u) = restrict (i.trans k) w := by
    rw [← restriction_commutes,eu]
    exact (distributionComplex n).restrict_trans i k w
  have hh : onCurrents V .hol (onCurrents V .anti (restrict i u)) = 0 := by
    rw [e,← restriction_commutes,h₁,map_zero]
  refine ⟨V,hxV,i.trans k,?_⟩
  rw [← e]
  exact correction hs (map_coefficients (restrictScalar i) hu) hh

theorem primitive_smooth {z : Local Ω} (hx : x ∈ Ω) (ht : z ∈ degree Ω 1 1)
    (hc : d (direction Ω) z = 0) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ h : V ≤ Ω,
      ∃ u ∈ degree V 1 0, ∃ v ∈ degree V 0 1,
        restrictSmooth h z = d (direction V) (u + v) := by
  obtain ⟨V,hxV,i,hs⟩ := neighbourhood hx
  refine ⟨V,hxV,i,smooth_primitive hs (total_mem (map_coefficients (regionMap i) ht) rfl) ?_⟩
  rw [← restrict_smooth_d,hc,map_zero]

end Potentials

end ANNS.ChapterIII.LocalDolbeault
