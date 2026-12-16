module

public import ANNS.ChapterII.SplittingLocal

/-! # ANNS II.3.108(i). Continuous splitting on every paracompact Hausdorff space

Patching takes place in the bundle of complex-linear Hom spaces. Near
each point only finitely many summands occur. Every frame calculation
is made where the corresponding local splitting is defined.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

open Set Function TopologicalSpace Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Splitting

section Algebra

variable {E D : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]

theorem complement (b : E →L[ℂ] D) (s : D →L[ℂ] E) (hs : ∀ w, b (s w) = w) :
    IsCompl b.toLinearMap.ker s.toLinearMap.range := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ h ⟨w,rfl⟩
    have hw : w = 0 := (hs w).symm.trans h
    rw [hw,map_zero]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨x - s (b x),?_,s (b x),⟨b x,rfl⟩,sub_add_cancel _ _⟩
    change b (x - s (b x)) = 0
    rw [map_sub,hs,sub_self]

end Algebra

variable {X : Type*} [TopologicalSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)]
    [∀ x,Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : X → Type*} [∀ x,AddCommGroup (W x)] [∀ x,TopologicalSpace (W x)]
    [∀ x,Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]

variable {ι : Type*} (ρ : PartitionOfUnity ι X univ) (s : ι → (x : X) → W x →L[ℂ] V x)

def average (x : X) : W x →L[ℂ] V x := ∑ i ∈ ρ.finsupport x, (ρ i x : ℂ) • s i x

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)] in
theorem average_coord (p x : X) :
    coord G F (average ρ s) p x =
      ∑ i ∈ ρ.finsupport x, (ρ i x : ℂ) • coord G F (s i) p x := by
  apply ContinuousLinearMap.ext
  intro w
  let a := trivializationAt F V p
  let c := trivializationAt G W p
  change a.continuousLinearMapAt ℂ x
    ((∑ i ∈ ρ.finsupport x, (ρ i x : ℂ) • s i x) (c.symmL ℂ x w)) = _
  simp only [sum_apply,smul_apply,map_sum,map_smul]
  rfl

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)] in
theorem average_continuous (h : ∀ i x, x ∈ tsupport (ρ i) → ContinuousAt (total G F (s i)) x) :
    Continuous (total G F (average ρ s)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id,?_⟩
  change ContinuousAt (coord G F (average ρ s) p) p
  have hi (i : ι) (hi : i ∈ ρ.fintsupport p) :
      ContinuousAt (fun x ↦ (ρ i x : ℂ) • coord G F (s i) p x) p := by
    have hc := h i p ((ρ.mem_fintsupport_iff p i).mp hi)
    rw [continuousAt_hom_bundle] at hc
    exact (Complex.continuous_ofReal.continuousAt.comp (ρ i).continuous.continuousAt).smul hc.2
  have hs : ContinuousAt (fun x ↦ ∑ i ∈ ρ.fintsupport p, (ρ i x : ℂ) • coord G F (s i) p x) p :=
    tendsto_finsetSum _ (fun i hi' ↦ (hi i hi').tendsto)
  apply hs.congr_of_eventuallyEq
  filter_upwards [ρ.eventually_finsupport_subset p] with x hx
  rw [average_coord]
  apply Finset.sum_subset hx
  intro i _ hi'
  have hz : ρ i x = 0 := by
    by_contra hn
    exact hi' ((ρ.mem_finsupport x).mpr hn)
  rw [hz,Complex.ofReal_zero,zero_smul]

variable {b : (x : X) → V x →L[ℂ] W x}

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)] in
theorem average_right (h : ∀ i x, x ∈ tsupport (ρ i) → ∀ w, b x (s i x w) = w)
    (x : X) (w : W x) : b x (average ρ s x w) = w := by
  simp only [average,sum_apply,smul_apply,map_sum,map_smul]
  calc
    _ = ∑ i ∈ ρ.finsupport x, (ρ i x : ℂ) • w := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [h i x (subset_closure ((ρ.mem_finsupport x).mp hi))]
    _ = w := by
      rw [← Finset.sum_smul,← Complex.ofReal_sum,ρ.sum_finsupport (mem_univ x),Complex.ofReal_one,one_smul]

theorem proposition_3_108_i [FiniteDimensional ℂ G] [T2Space X] [ParacompactSpace X]
    (hb : Continuous (total F G b)) (hp : ∀ x, Surjective (b x)) :
    ∃ S : (x : X) → W x →L[ℂ] V x, Continuous (total G F S) ∧
      (∀ x, (b x).comp (S x) = ContinuousLinearMap.id ℂ (W x)) ∧
      ∀ x, IsCompl (b x).toLinearMap.ker (S x).toLinearMap.range := by
  choose U ho hu s hs h using fun x ↦ local_splitting hb x (hp x)
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun x _ ↦ mem_iUnion.mpr ⟨x,hu x⟩)
  have h₁ := average_continuous ρ s (F := F) (G := G)
    (fun i _ hx ↦ (hs i).continuousAt ((ho i).mem_nhds (hρ i hx)))
  have h₂ := average_right ρ s (b := b) (fun i x hx ↦ h i x (hρ i hx))
  exact ⟨average ρ s,h₁,fun x ↦ ContinuousLinearMap.ext (h₂ x),fun x ↦ complement _ _ (h₂ x)⟩

end ANNS.ChapterII.Splitting
