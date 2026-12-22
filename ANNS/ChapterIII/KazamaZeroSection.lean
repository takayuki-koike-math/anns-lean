module

public import ANNS.ChapterIII.KazamaSuspension
public import ANNS.ChapterIII.KazamaLimitMap
public import ANNS.ChapterII.NeighborhoodIndices

/-! # ANNS III.2.200. The compact zero section and deletion in the suspension -/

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

/-- The complement of the punctured suspension in the full suspension. -/
def centre : Set (Total A hu) := (domain A hu starPlane : Set (Total A hu))ᶜ

theorem at_centre (hx : x ∈ upstairs) : π A hu x ∈ centre A hu ↔ x.2 = 0 := by
  change π A hu x ∉ domain A hu starPlane ↔ _
  rw [domain_iff A hu circular_star hx,star_mem,not_not]

theorem centre_closed : IsClosed (centre A hu) := (domain A hu starPlane).isOpen.isClosed_compl

def baseBand : Set ℂ := {z | A.h ≤ ‖z‖ ∧ ‖z‖ ≤ A.top}

theorem baseBand_compact : IsCompact (baseBand A) := by
  apply (isCompact_closedBall (0:ℂ) A.top).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  intro z hz
  exact mem_closedBall_zero_iff.mpr hz.2

theorem baseBand_nz (hz : z ∈ baseBand A) : z ≠ 0 := norm_pos_iff.mp (A.hpos.trans_le hz.1)

theorem centre_eq :
    centre A hu = π A hu '' (baseBand A ×ˢ ({0} : Set ℂ)) := by
  ext v
  constructor
  · intro h
    obtain ⟨x,i,j,rfl⟩ := representative A hu v
    have hx : x ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le i)
    exact ⟨x,⟨⟨i,j.le⟩,(at_centre A hu hx).mp h⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact (at_centre A hu (x:=x) (baseBand_nz A hx.1)).mpr hx.2

theorem centre_compact : IsCompact (centre A hu) := by
  rw [centre_eq]
  exact ((baseBand_compact A).prod isCompact_singleton).image_of_continuousOn
    ((π_cont A hu).mono (fun _ hx => baseBand_nz A hx.1))

theorem centre_in (p : 0 < r) : centre A hu ⊆ (domain A hu (disc false r) : Set (Total A hu)) := by
  rw [centre_eq]
  rintro _ ⟨x,hx,rfl⟩
  apply (domain_iff A hu (circular_disc false r) (x:=x) (baseBand_nz A hx.1)).mpr
  have h : x.2 = 0 := hx.2
  simp [mem_disc,h,p]

theorem punctured_eq (r : ℝ) :
    domain A hu (disc true r) = domain A hu (disc false r) ⊓ domain A hu starPlane := by
  ext v
  obtain ⟨x,i,j,rfl⟩ := representative A hu v
  have hx : x ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le i)
  change π A hu x ∈ domain A hu (disc true r) ↔
    π A hu x ∈ domain A hu (disc false r) ∧ π A hu x ∈ domain A hu starPlane
  rw [domain_iff A hu (circular_disc true r) hx,domain_iff A hu (circular_disc false r) hx,
    domain_iff A hu circular_star hx]
  simp [mem_disc,star_mem]

end ANNS.ChapterIII.Kazama.Suspension

