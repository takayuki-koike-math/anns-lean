module

public import ANNS.ChapterI.EllipticDistributionOverlap

/-! # Local representatives yield a unique genuine smooth section of the original bundle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

variable {T : C.DistributionSection} {v : C.Index → Fin r → Chart n → ℂ}

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem compatible_of_frame_law (u : C.Family)
    (he : ∀ j k a, EqOn (u j a).val
      (C.moveCoefficient j k a (fun b ↦ (u k b).val)) (C.mixedTransition C j k).source) :
    u ∈ C.compatible := by
  classical
  rintro j k ⟨x,hj,hk⟩
  have hj' := C.source_subset j hj
  have hk' := C.source_subset k hk
  let w := fun a ↦ (u k a).val (C.chart k x)
  let L := (C.trivialization k).coordChangeL ℂ (C.trivialization j) x
  have hw : w = ∑ b : Fin r,w b • Pi.single b (1:ℂ) := by
    ext b
    simp [Pi.single_apply]
  have hl : (fun a ↦ (u j a).val (C.chart j x)) = L w := by
    funext a
    have ht : C.chart j x ∈ (C.mixedTransition C j k).source :=
      ⟨(C.chart j).map_source hj,by
        change (C.chart j).symm (C.chart j x) ∈ (C.chart k).source
        rwa [(C.chart j).left_inv hj]⟩
    rw [he j k a ht,hw]
    have hc : C.mixedTransition C j k (C.chart j x) = C.chart k x :=
      congrArg (C.chart k) ((C.chart j).left_inv hj)
    simp only [moveCoefficient,mixedMatrix,hc,(C.chart j).left_inv hj,
      map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  change (C.trivialization j).symmₗ ℂ x (fun a ↦ (u j a).val (C.chart j x)) =
    (C.trivialization k).symmₗ ℂ x w
  rw [hl]
  unfold L
  rw [Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨hk',hj'⟩,
    ← (C.trivialization k).symmₗ_apply (R := ℂ) hk']
  have h := (C.trivialization j).symmₗ_linearMapAt (R := ℂ) hj'
    ((C.trivialization k).symmₗ ℂ x w)
  rw [(C.trivialization j).coe_linearMapAt_of_mem hj'] at h
  exact h

theorem glue_distribution
    (hs : ∀ j a,ContDiffOn ℝ ∞ (v j a) (C.chart j).target)
    (ht : ∀ j,IsRepresentative (T.coeff j) (v j) (C.chart j).target) :
    ∃ s : C.compatible,C.RepresentsSection T s := by
  let u : C.Family := fun j a ↦
    ⟨(C.chart j).target.indicator (v j a),
      (hs j a).congr fun _ hy ↦ indicator_of_mem hy _,
      fun _ hy ↦ indicator_of_notMem hy _⟩
  have hv (j a) : EqOn (u j a).val (v j a) (C.chart j).target := fun _ hy ↦ indicator_of_mem hy _
  have hu : u ∈ C.compatible := by
    apply C.compatible_of_frame_law
    intro j k a y hy
    refine (hv j a hy.1).trans ((C.distribution_transition hs ht j k a hy).trans ?_)
    exact Finset.sum_congr rfl fun b _ ↦ congrArg (_ * ·)
      (hv k b ((C.mixedTransition C j k).mapsTo hy).1).symm
  refine ⟨⟨u,hu⟩,?_⟩
  intro j a f hf hc h
  exact (ht j a f hf hc h).trans (density_local (hv j a).symm h)

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem unique_representative {s t : C.compatible} (hs : C.RepresentsSection T s)
    (ht : C.RepresentsSection T t) : s = t := by
  apply Subtype.ext
  funext j a
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ (C.chart j).target
  · exact IsRepresentative.unique (C.chart j).open_target
      (fun b ↦ (s.val j b).property.1) (fun b ↦ (t.val j b).property.1) (hs j) (ht j) a hy
  · rw [(s.val j a).property.2 y hy,(t.val j a).property.2 y hy]

end ANNS.SmoothBundle.CoordinateCover
