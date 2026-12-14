module

public import ANNS.ChapterI.CechDeRhamComplex
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A subordinate partition and the actual Cech row primitive

The partition is constructed on the open union, so no cover of the whole
ambient vector space is assumed. The locally finite weighted formula is
smooth across the boundaries of the smaller open sets.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology Classical

namespace ANNS.CechDeRham
open OpenEuclideanForms

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : ι → Opens E)

def ambient : Opens E := ⨆ i,U i

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem intersection_le_ambient {q : ℕ} (t : Fin (q+1) → ι) :
    intersection U t ≤ ambient U := fun _ hx ↦ (le_iSup U (t 0)) (hx 0)

def relativeOpen (i : ι) : Set (ambient U) := Subtype.val ⁻¹' (U i : Set E)

theorem exists_partition : ∃ P : SmoothPartitionOfUnity ι 𝓘(ℝ,E) (ambient U) univ,
    P.IsSubordinate (relativeOpen U) := by
  let : LocallyCompactSpace (ambient U) := ChartedSpace.locallyCompactSpace E (ambient U)
  apply SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ
  · intro i
    exact (U i).isOpen.preimage continuous_subtypeVal
  · intro x _
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
    exact mem_iUnion.mpr ⟨i,hi⟩

def partition : SmoothPartitionOfUnity ι 𝓘(ℝ,E) (ambient U) univ := (exists_partition U).choose

theorem partition_subordinate : (partition U).IsSubordinate (relativeOpen U) :=
  (exists_partition U).choose_spec

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (p q : ℕ)

def weightedSum (c : Cochain (F := F) U p (q+1)) (t : Fin (q+1) → ι) (x : E) :
    E [⋀^Fin p]→L[ℝ] F :=
  if hx : x ∈ ambient U then ∑ᶠ i,(partition U) i ⟨x,hx⟩ • c (Matrix.vecCons i t) x else 0

theorem weightedSum_apply (c : Cochain (F := F) U p (q+1)) (t : Fin (q+1) → ι)
    {x : E} (hx : x ∈ ambient U) :
    weightedSum U p q c t x=∑ᶠ i,(partition U) i ⟨x,hx⟩ • c (Matrix.vecCons i t) x :=
  dite_eq_left hx

theorem weightedSum_smooth (c : Cochain (F := F) U p (q+1)) (t : Fin (q+1) → ι) :
    ContDiffOn ℝ ∞ (weightedSum U p q c t) (intersection U t) := by
  intro x hx
  have hxW : x ∈ ambient U := intersection_le_ambient U t hx
  have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E [⋀^Fin p]→L[ℝ] F) ∞
      (fun y : ambient U ↦ ∑ᶠ i,(partition U) i y • c (Matrix.vecCons i t) y) ⟨x,hxW⟩ := by
    apply (partition U).contMDiffAt_finsum
    intro i hi
    have hxi : x ∈ U i := partition_subordinate U i hi
    have hxc : x ∈ intersection U (Matrix.vecCons i t) := by
      intro j
      exact Fin.cases hxi (fun k ↦ hx k) j
    have hs := (smooth (intersection U (Matrix.vecCons i t)) (c (Matrix.vecCons i t))).contDiffAt
      ((intersection U (Matrix.vecCons i t)).isOpen.mem_nhds hxc)
    exact hs.contMDiffAt.comp ⟨x,hxW⟩ contMDiff_subtypeVal.contMDiffAt
  have he : (fun y : ambient U ↦ weightedSum U p q c t y)=
      (fun y : ambient U ↦ ∑ᶠ i,(partition U) i y • c (Matrix.vecCons i t) y) := by
    funext y
    exact weightedSum_apply U p q c t y.property
  rw [← he] at h
  exact (contMDiffAt_subtype_iff.mp h).contDiffAt.contDiffWithinAt

def rowPrimitive (c : Cochain (F := F) U p (q+1)) : Cochain (F := F) U p q :=
  fun t ↦ pack (intersection U t) (weightedSum U p q c t) (weightedSum_smooth U p q c t)

theorem rowPrimitive_apply (c : Cochain (F := F) U p (q+1)) (t : Fin (q+1) → ι)
    {x : E} (hx : x ∈ intersection U t) :
    rowPrimitive U p q c t x=∑ᶠ i,(partition U) i ⟨x,intersection_le_ambient U t hx⟩ •
      c (Matrix.vecCons i t) x := by
  rw [rowPrimitive,pack_apply_mem _ _ _ hx,weightedSum_apply _ _ _ _ _ (intersection_le_ambient U t hx)]

end ANNS.CechDeRham
