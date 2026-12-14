module

public import ANNS.ChapterI.NativeCechForms
public import ANNS.ChapterI.ManifoldPartitionPullback

/-! # I.8.54: the native locally finite Cech row primitive

A subordinate partition is constructed on the open union. Pulling it back
to each chart domain proves smoothness of the actual fiberwise weighted
sum, including across the boundaries of the smaller open domains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial BigOperators Classical

namespace ANNS.NativeCechForms
open BundleConnection.Primal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    {ι : Type*} (U : ι → Opens M)

variable [T2Space M] [SigmaCompactSpace M]

def relativeOpen (i : ι) : Set (ambient U) := Subtype.val ⁻¹' (U i : Set M)

theorem exists_partition : ∃ P : SmoothPartitionOfUnity ι 𝓘(ℝ,E) (ambient U) univ,
    P.IsSubordinate (relativeOpen U) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : LocallyCompactSpace (ambient U) := ChartedSpace.locallyCompactSpace E (ambient U)
  apply SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ
  · intro i
    exact (U i).isOpen.preimage continuous_subtypeVal
  · intro x _
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
    exact mem_iUnion.mpr ⟨i,hi⟩

def partition : SmoothPartitionOfUnity ι 𝓘(ℝ,E) (ambient U) univ := (exists_partition (E := E) U).choose

theorem partition_subordinate : (partition (E := E) U).IsSubordinate (relativeOpen U) :=
  (exists_partition (E := E) U).choose_spec

def chartToAmbient (j : A.Index) : C^∞⟮𝓘(ℝ,E),Open.domain A (ambient U) j;𝓘(ℝ,E),ambient U⟯ :=
  ⟨fun y ↦ ⟨(A.chart j).symm y,y.property.2⟩,by
    apply (ContMDiff.subtypeVal_comp_iff (ambient U) _).mp
    exact (contMDiffOn_symm_of_mem_maximalAtlas (A.modelCover.chart_smooth j)).comp_contMDiff
      contMDiff_subtypeVal (fun y ↦ y.property.1)⟩

def chartPartition (j : A.Index) :
    SmoothPartitionOfUnity ι 𝓘(ℝ,E) (Open.domain A (ambient U) j) univ :=
  ManifoldPartitionPullback.pullback (partition (E := E) U) (chartToAmbient A U j)

def weightedSum (p q : ℕ) (c : Cochain A U p (q+1)) (t : Fin (q+1) → ι) :
    Section (E := E) (B := B) p := fun x ↦
  if hx : x ∈ ambient U then ∑ᶠ i,(partition (E := E) U) i ⟨x,hx⟩ • (c (Matrix.vecCons i t)).val x else 0

theorem weightedSum_apply (p q : ℕ) (c : Cochain A U p (q+1)) (t : Fin (q+1) → ι)
    {x : M} (hx : x ∈ ambient U) :
    weightedSum A U p q c t x=∑ᶠ i,(partition (E := E) U) i ⟨x,hx⟩ • (c (Matrix.vecCons i t)).val x :=
  dite_eq_left hx

theorem weightedSum_coordinate (p q : ℕ) (c : Cochain A U p (q+1)) (t : Fin (q+1) → ι)
    (j : A.Index) {y : E} (hy : y ∈ Open.domain A (ambient U) j) :
    coordinate A (weightedSum A U p q c t) j y=
      ∑ᶠ i,chartPartition A U j i ⟨y,hy⟩ • coordinate A (c (Matrix.vecCons i t)).val j y := by
  let P := partition (E := E) U
  let x : ambient U := ⟨(A.chart j).symm y,hy.2⟩
  let S := P.finsupport x
  let β : Section (E := E) (B := B) p := ∑ i ∈ S,P i x • (c (Matrix.vecCons i t)).val
  have he : weightedSum A U p q c t ((A.chart j).symm y)=β ((A.chart j).symm y) := by
    rw [weightedSum_apply A U p q c t hy.2]
    dsimp only [β]
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact (P.sum_finsupport_smul_eq_finsum x
      (fun i (_ : ambient U) ↦ (c (Matrix.vecCons i t)).val ((A.chart j).symm y))).symm
  rw [Open.coordinate_congr_at A _ β j y he]
  change (((coordinateLM A j).restrictScalars ℝ) (∑ i ∈ S,P i x • (c (Matrix.vecCons i t)).val)) y=_
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  exact P.sum_finsupport_smul_eq_finsum x
    (fun i (_ : ambient U) ↦ coordinate A (c (Matrix.vecCons i t)).val j y)

theorem weightedSum_smooth (p q : ℕ) (c : Cochain A U p (q+1)) (t : Fin (q+1) → ι) :
    Open.SmoothOn A (intersection U t) (weightedSum A U p q c t) := by
  intro j y hy
  have hyW : y ∈ Open.domain A (ambient U) j := ⟨hy.1,intersection_le_ambient U t hy.2⟩
  have H : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) ∞
      (fun z : Open.domain A (ambient U) j ↦ ∑ᶠ i,chartPartition A U j i z •
        coordinate A (c (Matrix.vecCons i t)).val j z) ⟨y,hyW⟩ := by
    apply (chartPartition A U j).contMDiffAt_finsum
    intro i hi
    have hxi : (A.chart j).symm y ∈ U i := partition_subordinate (E := E) U i
      (ManifoldPartitionPullback.pullback_tsupport (partition (E := E) U) (chartToAmbient A U j) i hi)
    have hxc : y ∈ Open.domain A (intersection U (Matrix.vecCons i t)) j :=
      ⟨hy.1,fun k ↦ Fin.cases hxi (fun l ↦ hy.2 l) k⟩
    have hs := ((c (Matrix.vecCons i t)).property.1 j).contDiffAt
      ((Open.domain A (intersection U (Matrix.vecCons i t)) j).isOpen.mem_nhds hxc)
    exact hs.contMDiffAt.comp ⟨y,hyW⟩ contMDiff_subtypeVal.contMDiffAt
  have he : (fun z : Open.domain A (ambient U) j ↦ coordinate A (weightedSum A U p q c t) j z)=
      (fun z : Open.domain A (ambient U) j ↦ ∑ᶠ i,chartPartition A U j i z •
        coordinate A (c (Matrix.vecCons i t)).val j z) := by
    funext z
    exact weightedSum_coordinate A U p q c t j z.property
  rw [← he] at H
  exact (contMDiffAt_subtype_iff.mp H).contDiffAt.contDiffWithinAt

def rowPrimitive (p q : ℕ) (c : Cochain A U p (q+1)) : Cochain A U p q :=
  fun t ↦ Open.pack A (intersection U t) (weightedSum A U p q c t) (weightedSum_smooth A U p q c t)

theorem rowPrimitive_apply (p q : ℕ) (c : Cochain A U p (q+1)) (t : Fin (q+1) → ι)
    {x : M} (hx : x ∈ intersection U t) :
    (rowPrimitive A U p q c t).val x=∑ᶠ i,(partition (E := E) U) i ⟨x,intersection_le_ambient U t hx⟩ •
      (c (Matrix.vecCons i t)).val x := by
  rw [rowPrimitive,Open.pack_apply A _ _ _ hx,
    weightedSum_apply A U p q c t (intersection_le_ambient U t hx)]

end ANNS.NativeCechForms
