module

public import ANNS.ChapterI.EllipticClosedRange
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # Compact Green operators from the elliptic estimate

The restricted operator on the ambient-orthogonal kernel complement is a
Banach-space isomorphism onto its proved closed range. Orthogonal projection
onto that range and its inverse construct a bounded strong-domain lift and
a compact ambient Green operator. Analytic hypotheses remain explicit here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Topology
open scoped InnerProductSpace

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j P : V →L[ℂ] H) (hj : Injective j) (hc : IsCompactOperator j)
    {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C)

def complementRangeMap : complement j P →L[ℂ] P.range :=
  (P.comp (complement j P).subtypeL).codRestrict P.range (fun x ↦ ⟨x.val,rfl⟩)

def complementRangeEquiv : complement j P ≃L[ℂ] P.range := by
  letI : CompleteSpace (complement j P) := (complement_closed j P).completeSpace_coe
  letI : CompleteSpace P.range := (range_closed j P hj hc hC hest).completeSpace_coe
  apply ContinuousLinearEquiv.ofBijective (complementRangeMap j P)
  · apply LinearMap.ker_eq_bot.mpr
    intro x y h
    exact complement_injective j P hj (congrArg Subtype.val h)
  · apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨v,hv⟩ := y.property
    obtain ⟨w,hw⟩ := exists_complement_preimage j P hc hC hest v
    exact ⟨w,Subtype.ext (hw.trans hv)⟩

theorem complementRangeEquiv_apply (x : complement j P) :
    (complementRangeEquiv j P hj hc hC hest x).val=P x.val := rfl

theorem complementRangeEquiv_symm_apply (y : P.range) :
    P ((complementRangeEquiv j P hj hc hC hest).symm y).val=y.val := by
  exact congrArg Subtype.val ((complementRangeEquiv j P hj hc hC hest).apply_symm_apply y)

def rangeProjection : H →L[ℂ] P.range := by
  letI : CompleteSpace P.range := (range_closed j P hj hc hC hest).completeSpace_coe
  exact P.range.orthogonalProjectionOnto

theorem rangeProjection_on_range (y : P.range) :
    rangeProjection j P hj hc hC hest y.val=y := by
  let : CompleteSpace P.range := (range_closed j P hj hc hC hest).completeSpace_coe
  exact P.range.orthogonalProjectionOnto_mem_subspace_eq_self y

theorem rangeProjection_residual (x : H) :
    x-(rangeProjection j P hj hc hC hest x).val ∈ P.rangeᗮ := by
  let : CompleteSpace P.range := (range_closed j P hj hc hC hest).completeSpace_coe
  exact P.range.sub_starProjection_mem_orthogonal x

def greenLift : H →L[ℂ] V :=
  (complement j P).subtypeL.comp ((complementRangeEquiv j P hj hc hC hest).symm.toContinuousLinearMap.comp
    (rangeProjection j P hj hc hC hest))

theorem greenLift_correct (x : H) :
    P (greenLift j P hj hc hC hest x)=(rangeProjection j P hj hc hC hest x).val :=
  complementRangeEquiv_symm_apply j P hj hc hC hest _

theorem greenLift_complement (x : H) :
    j (greenLift j P hj hc hC hest x) ∈ (ambientKernel j P)ᗮ :=
  ((complementRangeEquiv j P hj hc hC hest).symm (rangeProjection j P hj hc hC hest x)).property

theorem greenLift_on_range (y : P.range) : P (greenLift j P hj hc hC hest y.val)=y.val := by
  rw [greenLift_correct,rangeProjection_on_range]

theorem greenLift_inverse_complement (w : complement j P) :
    greenLift j P hj hc hC hest (P w.val)=w.val := by
  have h := rangeProjection_on_range j P hj hc hC hest (complementRangeEquiv j P hj hc hC hest w)
  rw [complementRangeEquiv_apply] at h
  change ((complementRangeEquiv j P hj hc hC hest).symm
    (rangeProjection j P hj hc hC hest (P w.val))).val=w.val
  rw [h,ContinuousLinearEquiv.symm_apply_apply]

def green : H →L[ℂ] H := j.comp (greenLift j P hj hc hC hest)

theorem green_compact : IsCompactOperator (green j P hj hc hC hest) :=
  hc.comp_clm (greenLift j P hj hc hC hest)

theorem green_graph (x : H) :
    (green j P hj hc hC hest x,(rangeProjection j P hj hc hC hest x).val) ∈
      (realization j P).graph := by
  rw [realization_graph j P hj]
  exact ⟨greenLift j P hj hc hC hest x,Prod.ext rfl (greenLift_correct j P hj hc hC hest x)⟩

theorem green_on_range_graph (y : P.range) :
    (green j P hj hc hC hest y.val,y.val) ∈ (realization j P).graph := by
  have h := green_graph j P hj hc hC hest y.val
  rwa [rangeProjection_on_range] at h

end ANNS.EllipticEstimate
