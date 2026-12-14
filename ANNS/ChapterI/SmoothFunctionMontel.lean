module

public import ANNS.Foundations
public import ANNS.ChapterI.SmoothFunctionCompleteness
public import ANNS.ChapterI.SmoothCoordinateSeminorms

/-! # Montel property of C∞(U), ANNS I.6.41

One additional derivative controls equicontinuity locally. Arzelà–Ascoli
on each compact set, followed by the closed full-jet embedding, proves
compactness of every closed von Neumann bounded set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bornology
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} (hU : IsOpen U) (K : CompactCover U)

/-- Every jet of a bounded smooth family is equicontinuous on each compact set. -/
theorem bounded_jet_equicontinuous (hK : K.CoversLocally)
    {B : Set (Space hU K)} (hB : IsVonNBounded ℂ B) (j m : ℕ) :
    Equicontinuous (fun f : B ↦ (jetLinearMap hU K j m f.val : K.sets j → E [×m]→L[ℝ] ℂ)) := by
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := hK x.val (K.subset j x.property)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hk
  obtain ⟨C, hC, hb⟩ := (withSeminorms hU K).isVonNBounded_iff_seminorm_bounded.mp hB (k, m + 1)
  refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), ?_⟩
  intro y hy f
  have hyr : y.val ∈ Metric.ball x.val r := (lt_min_iff.mp hy).1
  have hu : Metric.ball x.val r ⊆ U := hball.trans (K.subset k)
  have hd : ∀ z ∈ Metric.ball x.val r, HasFDerivWithinAt
      (iteratedFDerivWithin ℝ m f.val.val U)
      (fderivWithin ℝ (iteratedFDerivWithin ℝ m f.val.val U) U z)
      (Metric.ball x.val r) z := by
    intro z hz
    exact (((f.val.property.1.differentiableOn_iteratedFDerivWithin (m := m)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) hU.uniqueDiffOn z (hu hz)).hasFDerivWithinAt).hasFDerivAt
        (hU.mem_nhds (hu hz))).hasFDerivWithinAt
  have hd_bound : ∀ z ∈ Metric.ball x.val r,
      ‖fderivWithin ℝ (iteratedFDerivWithin ℝ m f.val.val U) U z‖ ≤ C := by
    intro z hz
    rw [norm_fderivWithin_iteratedFDerivWithin]
    exact (norm_jet_le_seminorm hU K k (m + 1) f.val (hball hz)).trans (hb f.val f.property).le
  have hmean := (convex_ball x.val r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd hd_bound (Metric.mem_ball_self hr) hyr
  have hsmall : C * ‖y.val - x.val‖ < ε := by
    apply (lt_div_iff₀' hC).mp
    simpa only [Subtype.dist_eq, dist_eq_norm] using (lt_min_iff.mp hy).2
  have hmean' : dist (jetLinearMap hU K j m f.val x) (jetLinearMap hU K j m f.val y) ≤
      C * ‖y.val - x.val‖ := by
    rw [dist_eq_norm']
    exact hmean
  exact hmean'.trans_lt hsmall

/-- Arzelà–Ascoli in the compact-open topology of actual continuous maps. -/
theorem compact_closure_of_equicontinuous {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup Y] [CompleteSpace Y]
    {S : Set C(X, Y)} (he : Equicontinuous (fun f : S ↦ (f.val : X → Y)))
    (hb : ∃ Q : Set Y, IsCompact Q ∧ ∀ f ∈ S, ∀ x, f x ∈ Q) : IsCompact (closure S) := by
  obtain ⟨Q, hQ, hbound⟩ := hb
  let : T2Space (UniformOnFun X Y {A | IsCompact A}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr
      (fun x ↦ mem_sUnion_of_mem (mem_singleton x) isCompact_singleton))
  exact ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ h ↦ h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun A _ ↦ he.equicontinuousOn A)
    (fun _ _ x _ ↦ ⟨Q, hQ, fun f hf ↦ hbound f hf x⟩)

/-- A bounded family has relatively compact image in every compact jet space. -/
theorem bounded_jet_compact_closure [FiniteDimensional ℝ E]
    (hK : K.CoversLocally) {B : Set (Space hU K)} (hB : IsVonNBounded ℂ B) (j m : ℕ) :
    IsCompact (closure (jetLinearMap hU K j m '' B)) := by
  classical
  let := finiteDimensional_jet (Module.finBasis ℝ E) m
  have he := bounded_jet_equicontinuous hU K hK hB j m
  apply compact_closure_of_equicontinuous
  · let pick : (jetLinearMap hU K j m '' B) → B := fun f ↦
      ⟨f.property.choose, f.property.choose_spec.1⟩
    have hp (f : jetLinearMap hU K j m '' B) : jetLinearMap hU K j m (pick f).val = f.val :=
      f.property.choose_spec.2
    have H := he.comp pick
    simpa only [Function.comp_def, hp] using H
  · obtain ⟨C, _, hb⟩ := (withSeminorms hU K).isVonNBounded_iff_seminorm_bounded.mp hB (j, m)
    refine ⟨Metric.closedBall 0 C, isCompact_closedBall 0 C, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ x
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((jetLinearMap hU K j m f).norm_coe_le_norm x).trans (hb f hf).le

/-- I.6.41 (Montel): every closed TVS-bounded subset of C∞(U) is compact. -/
theorem isCompact_of_closed_bounded [FiniteDimensional ℝ E]
    (hK : K.CoversLocally) {B : Set (Space hU K)}
    (hclosed : IsClosed B) (hB : IsVonNBounded ℂ B) : IsCompact B := by
  have hemb : IsClosedEmbedding (fullJet hU K) :=
    ⟨⟨fullJet_isInducing hU K, fullJet_injective hU K⟩, fullJet_range_closed hU K hK⟩
  have hc := isCompact_univ_pi (fun i : ℕ × ℕ ↦ bounded_jet_compact_closure hU K hK hB i.1 i.2)
  have himage : IsCompact (fullJet hU K '' B) := hc.of_isClosed_subset
    (hemb.isClosedMap _ hclosed) (by
      rintro _ ⟨f, hf, rfl⟩ i _
      exact subset_closure ⟨f, hf, rfl⟩)
  exact hemb.isEmbedding.isCompact_iff.mpr himage

end ANNS.SmoothFunctions
