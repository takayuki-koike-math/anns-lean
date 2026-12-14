module

public import ANNS.ChapterI.CompactPencilGap

/-! # ANNS I.8.34 — spectrum on the orthogonal kernel complement

The realized reduced domain has the strong norm. A two-sided inverse into
this domain is stronger than a bounded inverse into the ambient space.
The spectrum is defined before choosing an estimate or inverse.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology
open scoped ComplexOrder

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j P : V →L[ℂ] H)

def reducedSpectrum : Set ℂ :=
  {z | ¬ ∃ R : P.range →L[ℂ] complement j P,
    (∀ y : P.range, P (R y).val - z • j (R y).val = y.val) ∧
    ∀ w : complement j P, ∀ y : P.range, P w.val - z • j w.val = y.val → R y = w}

def reducedInclusion (hr : (ambientKernel j P)ᗮ = P.range) :
    complement j P →L[ℂ] P.range :=
  (j.comp (complement j P).subtypeL).codRestrict P.range
    (fun v ↦ by rw [← hr]; exact v.property)

omit [CompleteSpace V] in
theorem reducedInclusion_compact (hc : IsCompactOperator j)
    (hr : (ambientKernel j P)ᗮ = P.range) : IsCompactOperator (reducedInclusion j P hr) := by
  let : CompleteSpace P.range := by rw [← hr]; infer_instance
  let L := j.comp (complement j P).subtypeL
  obtain ⟨K,hK,hb⟩ := (isCompactOperator_iff_image_ball_subset_compact
    L.toLinearMap zero_lt_one).mp (hc.comp_clm (complement j P).subtypeL)
  apply (isCompactOperator_iff_image_ball_subset_compact
    (reducedInclusion j P hr).toLinearMap zero_lt_one).mpr
  refine ⟨_,P.range.subtypeₗᵢ.isometry.isClosedEmbedding.isCompact_preimage hK,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hb ⟨v,hv,rfl⟩

omit [CompleteSpace V] [CompleteSpace H] in
theorem reducedSpectrum_eq (hr : (ambientKernel j P)ᗮ = P.range)
    (T : complement j P ≃L[ℂ] P.range) (hT : ∀ w, (T w).val = P w.val) :
    reducedSpectrum j P = BanachPencil.domainSpectrum T (reducedInclusion j P hr) := by
  ext z
  apply not_congr
  apply exists_congr
  intro R
  apply and_congr
  · constructor
    · intro h y
      apply Subtype.ext
      change (T (R y)).val - z • j (R y).val = y.val
      rw [hT,h]
    · intro h y
      rw [← hT]
      exact congrArg Subtype.val (h y)
  · constructor
    · intro h w
      apply h
      change _ = (T w).val - z • j w.val
      rw [hT]
    · intro h w y hy
      have h' : T w - z • reducedInclusion j P hr w = y := by
        apply Subtype.ext
        change (T w).val - z • j w.val = y.val
        rwa [hT]
      rw [← h',h]

theorem reducedSpectrum_lower (hj : Injective j) (hc : IsCompactOperator j)
    {A : ℝ} (hA : 0 ≤ A) (ha : Estimate j P A)
    (hr : (ambientKernel j P)ᗮ = P.range)
    (hp : ∀ v, 0 ≤ inner ℂ (j v) (P v))
    {C : ℝ} (hC : 0 < C) (he : ∀ v, j v ∈ (ambientKernel j P)ᗮ → ‖j v‖ ≤ C * ‖P v‖) :
    reducedSpectrum j P ⊆ Complex.ofReal '' Ici C⁻¹ := by
  let : CompleteSpace P.range := (range_closed j P hj hc hA ha).completeSpace_coe
  rw [reducedSpectrum_eq j P hr (complementRangeEquiv j P hj hc hA ha)
    (complementRangeEquiv_apply j P hj hc hA ha)]
  exact BanachPencil.domainSpectrum_lower _ _ (reducedInclusion_compact j P hc hr)
    (fun w ↦ hp w.val) hC (fun w ↦ he w.val w.property)

end ANNS.EllipticEstimate
