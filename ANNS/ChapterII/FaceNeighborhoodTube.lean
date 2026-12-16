module

public import ANNS.ChapterII.FaceNeighborhoodFibers

/-! # ANNS II.3.117. A smaller open set containing every segment it starts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars OrderedCech.TopologicalComparison.Barycentric
open Set Topology Filter
open scoped Classical unitInterval
universe u v
variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} (Δ : Set (Finset ι))
    {x y : realization K} {s : Finset ι} {a b : ℝ}

variable (U : Set (realization K))

def inside : Set (domain K Δ) := {z | ∀ t, segment Δ t z ∈ U}

theorem isOpen_inside (hu : IsOpen U) : IsOpen (inside Δ U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have he : (univ : Set I) ×ˢ {z} ⊆
      (fun p : I × domain K Δ ↦ segment Δ p.1 p.2) ⁻¹' U := by
    rintro ⟨t,y⟩ ⟨_,h⟩
    have e : y = z := h
    subst y
    exact hz t
  obtain ⟨A,B,_,hb,ha,hz',h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hu.preimage (continuous_segment Δ)) he
  exact mem_of_superset (hb.mem_nhds (hz' rfl)) (fun y hy t ↦ h (a := (t,y))
    ⟨ha (mem_univ _),hy⟩)

def tube : Set (realization K) :=
  {x | ∃ hx : x ∈ domain K Δ, (⟨x,hx⟩ : domain K Δ) ∈ inside Δ U}

theorem isOpen_tube (hu : IsOpen U) : IsOpen (tube Δ U) := by
  have he : tube Δ U = Subtype.val '' inside Δ U := by
    ext x
    constructor
    · rintro ⟨h,k⟩
      exact ⟨⟨x,h⟩,k,rfl⟩
    · rintro ⟨⟨_,h⟩,k,rfl⟩
      exact ⟨h,k⟩
  rw [he]
  exact (isOpen_domain Δ).isOpenMap_subtypeVal _ (isOpen_inside Δ U hu)

theorem carrier_subset_tube (h : carrier K Δ ⊆ U) : carrier K Δ ⊆ tube Δ U := by
  intro x hx
  refine ⟨subset_domain Δ hx,fun t ↦ ?_⟩
  rw [segment_fixed Δ t _ hx]
  exact h hx

theorem tube_subset : tube Δ U ⊆ U := by
  rintro x ⟨hx,k⟩
  simpa only [segment_one] using k 1

theorem tube_mono {V : Set (realization K)} (h : U ⊆ V) : tube Δ U ⊆ tube Δ V := by
  rintro x ⟨hx,k⟩
  exact ⟨hx,fun t ↦ h (k t)⟩

theorem stays (z : domain K Δ) (h : z ∈ inside Δ U) (t : I) :
    segment Δ t z ∈ tube Δ U := by
  have hs : slide Δ t z ∈ inside Δ U := by
    intro u
    rw [segment_slide]
    exact h _
  exact ⟨(slide Δ t z).property,hs⟩

end ANNS.ChapterII.FaceNeighborhood
