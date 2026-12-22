module

public import ANNS.ChapterIII.KazamaZeroSection

/-! # ANNS III.2.200. The disc domains form a fundamental neighborhood system of the zero section -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII
variable {W L : Opens (Total A hu)} {b : Bool}

theorem tube (h : centre A hu ⊆ (W : Set (Total A hu))) :
    ∃ r : ℝ, 0 < r ∧ domain A hu (disc false r) ≤ W := by
  let P := π A hu ⁻¹' (W : Set (Total A hu))
  have k : baseBand A ×ˢ ({0} : Set ℂ) ⊆ interior P := by
    intro x hx
    have a : x ∈ upstairs := baseBand_nz A hx.1
    have z : π A hu x ∈ W := h ((at_centre A hu a).mpr hx.2)
    exact mem_interior_iff_mem_nhds.mpr
      (((π_cont A hu).continuousAt (open_upstairs.mem_nhds a)).preimage_mem_nhds
        (W.isOpen.mem_nhds z))
  obtain ⟨S,T,_,o,l,b,d⟩ :=
    generalized_tube_lemma (baseBand_compact A) isCompact_singleton isOpen_interior k
  obtain ⟨r,p,e⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (b (mem_singleton (0:ℂ))))
  refine ⟨r,p,?_⟩
  intro v hv
  obtain ⟨x,i,j,rfl⟩ := representative A hu v
  have a : x ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le i)
  have w := (domain_iff A hu (circular_disc false r) a).mp hv
  have m : x.2 ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (mem_disc.mp w).1
  change x ∈ P
  exact interior_subset (d (show x ∈ S ×ˢ T from ⟨l ⟨i,j.le⟩,e m⟩))

abbrev Around := NeighborhoodIndex (centre A hu)

def tubes (i : Radii) : Around A hu :=
  ⟨domain A hu (disc false (size i)),centre_in A hu (size_pos i)⟩

theorem tubes_mono : Monotone (tubes A hu) :=
  fun _ _ h => domain_mono A hu (narrow false (size_mono h))

theorem tubes_cofinal (W : Around A hu) : ∃ i : Radii, W ≤ tubes A hu i := by
  obtain ⟨r,p,e⟩ := tube A hu (W:=W.val) W.property
  exact ⟨index p,e⟩

theorem tubes_fundamental :
    FundamentalNeighborhoodSystem (centre A hu) (range (tubes A hu)) := by
  intro W
  obtain ⟨i,h⟩ := tubes_cofinal A hu W
  exact ⟨tubes A hu i,⟨i,rfl⟩,(tubes A hu i).property,h⟩

def part (b : Bool) (W : Around A hu) : Opens (Total A hu) :=
  if b then W.val ⊓ domain A hu starPlane else W.val

theorem punctured_part (W : Around A hu) :
    (part A hu true W : Set (Total A hu)) = (W.val : Set (Total A hu)) \ centre A hu := by
  ext x
  change x ∈ W.val ∧ x ∈ domain A hu starPlane ↔ x ∈ W.val ∧ x ∉ centre A hu
  exact and_congr_right' not_not.symm

theorem part_mono (b : Bool) {W L : Around A hu} (h : W ≤ L) :
    part A hu b L ≤ part A hu b W := by
  have i : L.val ≤ W.val := h
  cases b
  · exact i
  exact inf_le_inf_right _ i

theorem part_le (W : Around A hu) : part A hu true W ≤ part A hu false W :=
  inf_le_left

theorem part_tube (b : Bool) (i : Radii) :
    part A hu b (tubes A hu i) = domain A hu (disc b (size i)) := by
  cases b
  · rfl
  exact (punctured_eq A hu (size i)).symm

end ANNS.ChapterIII.Kazama.Suspension

