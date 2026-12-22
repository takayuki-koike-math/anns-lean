module

public import ANNSUeda.Suspension.Cylinder

/-! # ANNS IV.7. The multiplicative presentation of the marked base, for arbitrary |a| > 1. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

def annularRatio := cyl S.τ

theorem annularRatio_large : 1 < ‖S.annularRatio‖ := cyl_pos.mpr S.upper

def projection (ζ : ℂ) := S.base (logarithm ζ)

theorem proj_cyl (z : ℂ) : S.projection (cyl z) = S.base z := by
  obtain ⟨m,hm⟩ := cyl_eq.mp (cyl_log (cyl_nonzero z))
  unfold projection
  have h : S.base (m:ℂ) = 0 := by simpa using S.period m 0
  rw [hm,map_add,h,zero_add]

theorem projection_iff {ζ ξ : ℂ} (hζ : ζ ≠ 0) (hξ : ξ ≠ 0) :
    S.projection ζ = S.projection ξ ↔ ∃ n : ℤ, ζ = S.annularRatio ^ n * ξ := by
  unfold projection
  rw [← sub_eq_zero,← map_sub,S.period_iff]
  constructor
  · rintro ⟨m,n,h⟩
    have he : cyl (logarithm ζ) = cyl ((n:ℂ)*S.τ + logarithm ξ) :=
      cyl_eq.mpr ⟨m,by rw [← add_assoc];exact sub_eq_iff_eq_add.mp h⟩
    rw [cyl_log hζ,cyl_add,cyl_log hξ,cyl_zmul] at he
    exact ⟨n,he⟩
  · rintro ⟨n,h⟩
    have he : cyl (logarithm ζ) = cyl ((n:ℂ)*S.τ + logarithm ξ) := by
      rw [cyl_log hζ,cyl_add,cyl_log hξ,cyl_zmul]
      exact h
    obtain ⟨m,hm⟩ := cyl_eq.mp he
    exact ⟨m,n,sub_eq_iff_eq_add.mpr (by rw [hm,add_assoc])⟩

theorem projection_surj : SurjOn S.projection ({0}ᶜ : Set ℂ) univ := by
  intro x _
  obtain ⟨z,hz⟩ := S.lattice.surjective x
  exact ⟨cyl z,cyl_nonzero _,(S.proj_cyl z).trans hz⟩

theorem all_ratios {a : ℂ} (ha : 1 < ‖a‖) (g : Germ) :
    ∃ T : Data, T.annularRatio = a ∧ T.germ = g :=
  ⟨⟨logarithm a,log_height ha,g⟩,cyl_log (norm_pos_iff.mp (lt_trans zero_lt_one ha)),rfl⟩

end Data

end
end ANNS.ChapterIV.Suspension
