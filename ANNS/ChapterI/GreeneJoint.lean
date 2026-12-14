module

public import ANNS.ChapterI.GreeneEvaluation

/-! # Banach–Steinhaus upgrades separate continuity to joint continuity on the jet domain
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

namespace ANNS.GreeneWu
open Module

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup H] [Module ℝ H] {k : ℕ} {K : Set E} {T : E → H →ₗ[ℝ] ℝ}
variable [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    [BaireSpace H]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem joint_on_compact (hk : IsCompact K)
    (ht : ∀ h,ContinuousOn (fun x ↦ T x h) K)
    (hc : ∀ x ∈ K,Continuous (T x)) :
    ContinuousOn (fun p : E × H ↦ T p.1 p.2) (K ×ˢ univ) := by
  let : UniformSpace H := IsTopologicalAddGroup.rightUniformSpace H
  let : IsUniformAddGroup H := isUniformAddGroup_of_addCommGroup
  let L : K → H →L[ℝ] ℝ := fun x ↦ ⟨T x.val,hc _ x.property⟩
  have hL : UniformEquicontinuous (DFunLike.coe ∘ L) := by
    apply PolynormableSpace.banach_steinhaus
    intro h
    apply ((hk.image_of_continuousOn (ht h)).isVonNBounded ℝ).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  rintro ⟨x,h⟩ ⟨hx,_⟩
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V,hV,hb⟩ := Metric.equicontinuousAt_iff_pair.mp (hL.equicontinuous h) (ε/2) (by positivity)
  have hf : Tendsto Prod.fst (𝓝[K ×ˢ (univ : Set H)] (x,h)) (𝓝[K] x) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hy ↦ hy.1)
  have hs : Tendsto Prod.snd (𝓝[K ×ˢ (univ : Set H)] (x,h)) (𝓝 h) :=
    continuous_snd.continuousWithinAt
  filter_upwards [hs hV,((ht h x hx).tendsto.comp hf).eventually
    (Metric.ball_mem_nhds _ (half_pos hε)),self_mem_nhdsWithin] with y hy he hy'
  exact (dist_triangle _ (T y.1 h) _).trans_lt (by
    have hw : dist (T y.1 y.2) (T y.1 h) < ε/2 :=
      hb y.2 hy h (mem_of_mem_nhds hV) ⟨y.1,hy'.1⟩
    change dist (T y.1 h) (T x h) < ε/2 at he
    exact (add_lt_add hw he).trans_eq (add_halves ε))

theorem joint_on_open {U : Set E} (ho : IsOpen U)
    (ht : ∀ h,ContinuousOn (fun x ↦ T x h) U)
    (hc : ∀ x ∈ U,Continuous (T x)) :
    ContinuousOn (fun p : E × H ↦ T p.1 p.2) (U ×ˢ univ) := by
  rintro ⟨x,h⟩ ⟨hx,_⟩
  obtain ⟨L,hL,hm,he⟩ := exists_compact_subset ho hx
  exact ((joint_on_compact hL (fun f ↦ (ht f).mono he) (fun y hy ↦ hc y (he hy)))
    (x,h) ⟨interior_subset hm,mem_univ _⟩ |>.continuousAt
      (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hm) univ_mem)).continuousWithinAt

end ANNS.GreeneWu
