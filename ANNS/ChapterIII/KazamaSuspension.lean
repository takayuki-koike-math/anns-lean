module

public import ANNS.ChapterIII.KazamaOverlap
public import ANNS.ChapterIII.LiftImmersion

/-! # ANNS III.2.198–200. The open quotient, its fibres and its pure two-dimensional manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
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
variable (c : Circular U)

abbrev sheet (U : Opens ℂ) := upstairs ∩ Prod.snd ⁻¹' (U : Set ℂ)

theorem sheet_open (U : Opens ℂ) : IsOpen (sheet U) :=
  open_upstairs.inter (U.isOpen.preimage continuous_snd)

def ontoDomain (c : Circular U) (x : sheet U) : domain A hu U :=
  ⟨π A hu x.val,(domain_iff A hu c x.property.1).mpr x.property.2⟩

theorem orbit_iff (x y : sheet U) :
    ontoDomain A hu c x = ontoDomain A hu c y ↔ ∃ n : ℤ,iterate a u n x.val = y.val :=
  Subtype.ext_iff.trans (π_fibres A hu x.property.1 y.property.1)

theorem quotient_map : IsOpenQuotientMap (ontoDomain A hu c) := by
  have i : sheet U ⊆ upstairs := inter_subset_left
  constructor
  · rintro ⟨v,hv⟩
    change v ∈ (domain A hu U : Set (Total A hu)) at hv
    rw [quotient_region A hu c] at hv
    obtain ⟨x,hx,rfl⟩ := hv
    exact ⟨⟨x,hx⟩,rfl⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp ((π_cont A hu).mono i)).subtype_mk _
  intro T h
  have e : ontoDomain A hu c '' T =
      Subtype.val ⁻¹' ((sheet U).domRestrict (π A hu) '' T) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
    rintro ⟨x,hx,k⟩
    exact ⟨x,hx,Subtype.ext k⟩
  rw [e]
  exact (π_map_open A hu (sheet_open U) i T h).preimage continuous_subtypeVal

def restrictedAtlas (U : Opens ℂ) := (atlas A hu).openAtlas (domain A hu U)
theorem restricted_pure (U : Opens ℂ) : (restrictedAtlas A hu U).Pure 2 := fun _ => rfl
theorem restricted_manifold (U : Opens ℂ) :
    IsComplexManifold (restrictedAtlas A hu U).object := (restrictedAtlas A hu U).manifold

include c in
theorem projection_holomorphic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Total A hu → E} :
    (∀ y ∈ domain A hu U, (atlas A hu).Good f y) ↔ AnalyticOnNhd ℂ (f ∘ π A hu) (sheet U) := by
  constructor
  · intro h x hx
    exact (good_iff A hu f hx.1).mp (h _ ((domain_iff A hu c hx.1).mpr hx.2))
  intro h y hy
  obtain ⟨x,i,j,rfl⟩ := representative A hu y
  have hx : x ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le i)
  exact (good_iff A hu f hx).mpr (h x ⟨hx,(domain_iff A hu c hx).mp hy⟩)

end ANNS.ChapterIII.Kazama.Suspension

