module

public import ANNS.ChapterI.StrongTopologies

/-! # ANNS I.6.38–40: the strong continuous dual

Mackey's theorem identifies the weakly bounded indexing sets in ANNS with
the original bounded sets used by mathlib's `StrongDual`. We prove that the
identity is a continuous linear equivalence. Thus the operator-norm topology
in I.6.38 and the transpose in I.6.39 use the actual existing mathlib objects.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Topology

namespace ANNS.DualPair

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Mackey's theorem in the notation used to index the strong dual topology. -/
theorem weaklyBounded_evaluation_iff [PolynormableSpace ℂ V] (A : Set V) :
    WeaklyBounded (topDualPairing ℂ V) A ↔ TVS.Bounded A := by
  have he : (toWeakSpace ℂ V) '' A =
      (show Set (WeakBilin (topDualPairing ℂ V).flip) from A) := by
    ext x
    exact ⟨fun ⟨y, hy, he⟩ ↦ he ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  unfold WeaklyBounded
  conv_lhs => rw [← he]
  exact (TVS.bounded_iff_weak_bounded A).symm

/-- Each ANNS strong seminorm is continuous for mathlib's bounded-convergence topology. -/
theorem continuous_strongSeminorm [PolynormableSpace ℂ V]
    (A : BoundedSet (topDualPairing ℂ V)) :
    Continuous (strongSeminorm (topDualPairing ℂ V) A) := by
  have hA := (TVS.bounded_iff_isVonNBounded A.val).mp
    ((weaklyBounded_evaluation_iff A.val).mp A.property.2)
  apply Seminorm.continuous' (r := 1)
  filter_upwards [ContinuousLinearMap.eventually_nhds_zero_mapsTo
    (σ := RingHom.id ℂ) hA (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)] with f hf
  rw [Seminorm.mem_closedBall, sub_zero]
  rw [strongSeminorm_apply]
  let : Nonempty A.val := A.property.1.to_subtype
  apply ciSup_le
  intro x
  exact (show ‖f x.val‖ ≤ 1 from by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf x.property)

/-- Identity from mathlib's strong dual to the exact ANNS strong topology. -/
def dualToStrong [PolynormableSpace ℂ V] :
    StrongDual ℂ V →L[ℂ] Strong (topDualPairing ℂ V) where
  toLinearMap := LinearMap.id
  cont := (strong_withSeminorms (topDualPairing ℂ V)).continuous_of_continuous_comp
    (E := StrongDual ℂ V) LinearMap.id (fun A ↦ by
      simpa only [Seminorm.comp_id] using continuous_strongSeminorm A)

/-- Identity in the other direction, proved directly from the bounded-convergence basis. -/
def strongToDual [PolynormableSpace ℂ V] :
    Strong (topDualPairing ℂ V) →L[ℂ] StrongDual ℂ V where
  toLinearMap := (strongLinearEquiv (topDualPairing ℂ V)).toLinearMap
  cont := by
    apply continuous_of_continuousAt_zero
      (strongLinearEquiv (topDualPairing ℂ V)).toLinearMap
    change Tendsto (strongLinearEquiv (topDualPairing ℂ V))
      (𝓝 (0 : Strong (topDualPairing ℂ V))) (𝓝 (0 : StrongDual ℂ V))
    rw [ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
    rintro ⟨A, U⟩ ⟨hA, hU⟩
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall (by simp)
    let A' : BoundedSet (topDualPairing ℂ V) := ⟨A, hne,
      (weaklyBounded_evaluation_iff A).mpr ((TVS.bounded_iff_isVonNBounded A).mpr hA)⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [Seminorm.ball_mem_nhds
      ((strong_withSeminorms (topDualPairing ℂ V)).continuous_seminorm A') hε] with f hf
    intro x hx
    apply hsub
    rw [Metric.mem_ball, dist_zero_right]
    rw [Seminorm.mem_ball, sub_zero] at hf
    exact (pairing_le_strongSeminorm (topDualPairing ℂ V) A' hx f).trans_lt hf

/-- ANNS β(V-dual,V) and mathlib StrongDual have exactly the same topology. -/
def strongDualEquiv [PolynormableSpace ℂ V] :
    StrongDual ℂ V ≃L[ℂ] Strong (topDualPairing ℂ V) where
  __ := (LinearEquiv.refl ℂ (StrongDual ℂ V))
  continuous_toFun := (dualToStrong (V := V)).continuous
  continuous_invFun := (strongToDual (V := V)).continuous

@[simp] theorem strongDualEquiv_apply [PolynormableSpace ℂ V] (f : StrongDual ℂ V) :
    strongDualEquiv f = f := rfl

end ANNS.DualPair

namespace ANNS.DualPair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The closed unit ball is an allowed indexing set for β(V-dual,V). -/
def unitBallSet : BoundedSet (topDualPairing ℂ V) :=
  ⟨Metric.closedBall 0 1, ⟨0, by simp⟩, (weaklyBounded_evaluation_iff _).mpr
    ((TVS.bounded_iff_isVonNBounded _).mpr
      ((NormedSpace.isVonNBounded_iff ℂ).mpr Metric.isBounded_closedBall))⟩

/-- Appendix I.6.38: the unit-ball strong seminorm is exactly the operator norm. -/
theorem strongSeminorm_unitBall (f : StrongDual ℂ V) :
    strongSeminorm (topDualPairing ℂ V) (unitBallSet (V := V)) f = ‖f‖ := by
  let : Nonempty (unitBallSet (V := V)).val := (unitBallSet (V := V)).property.1.to_subtype
  apply le_antisymm
  · rw [strongSeminorm_apply]
    apply ciSup_le
    intro x
    have hx : ‖(x.val : V)‖ ≤ 1 := by
      simpa only [unitBallSet, Metric.mem_closedBall, dist_zero_right] using x.property
    exact (f.le_opNorm x.val).trans (by nlinarith [norm_nonneg f])
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (apply_nonneg _ f)
    intro x hx
    apply pairing_le_strongSeminorm (topDualPairing ℂ V) (unitBallSet (V := V))
    change x ∈ Metric.closedBall 0 1
    simp only [Metric.mem_closedBall, dist_zero_right, hx, le_refl]

end ANNS.DualPair

namespace ANNS.TVS

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]

/-- Continuous linear maps preserve TVS bounded sets. No local convexity is needed. -/
theorem Bounded.image [ContinuousSMul ℂ V] [ContinuousSMul ℂ W]
    {A : Set V} (hA : Bounded A) (f : V →L[ℂ] W) : Bounded (f '' A) :=
  (bounded_iff_isVonNBounded _).mpr (((bounded_iff_isVonNBounded _).mp hA).image f)

/-- The transpose between the ANNS strong dual topologies is continuous. -/
def strongTranspose [PolynormableSpace ℂ V] [PolynormableSpace ℂ W] (f : V →L[ℂ] W) :
    DualPair.Strong (topDualPairing ℂ W) →L[ℂ] DualPair.Strong (topDualPairing ℂ V) :=
  (DualPair.dualToStrong (V := V)).comp
    ((ContinuousLinearMap.precomp ℂ f).comp (DualPair.strongToDual (V := W)))

@[simp] theorem strongTranspose_apply [PolynormableSpace ℂ V] [PolynormableSpace ℂ W]
    (f : V →L[ℂ] W) (g : DualPair.Strong (topDualPairing ℂ W)) (x : V) :
    DualPair.strongLinearEquiv (topDualPairing ℂ V) (strongTranspose f g) x =
      DualPair.strongLinearEquiv (topDualPairing ℂ W) g (f x) := rfl

end ANNS.TVS

namespace ANNS.ChapterI

/-- I.6.38: the identity is a homeomorphism from the operator-norm dual to β(V-dual,V). -/
def mini_6_38 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    StrongDual ℂ V ≃L[ℂ] DualPair.Strong (topDualPairing ℂ V) := DualPair.strongDualEquiv

/-- I.6.39(i): continuous linear images of bounded sets are bounded. -/
theorem mini_6_39_i {V W : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [ContinuousSMul ℂ V] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [ContinuousSMul ℂ W] (f : V →L[ℂ] W) {A : Set V} (hA : TVS.Bounded A) :
    TVS.Bounded (f '' A) := hA.image f

/-- I.6.39(ii): the adjoint as an actual continuous linear map for the strong topologies. -/
abbrev mini_6_39_ii {V W : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [PolynormableSpace ℂ V] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [PolynormableSpace ℂ W] (f : V →L[ℂ] W) := TVS.strongTranspose f

/-- I.6.40: weak-star uses the original space as the pairing partner. -/
abbrev remark_6_40_weakStar (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] :=
  WeakDual ℂ V

/-- I.6.40: weak uses the continuous dual of the strong dual as the pairing partner. -/
abbrev remark_6_40_weak (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] :=
  WeakSpace ℂ (StrongDual ℂ V)

end ANNS.ChapterI
