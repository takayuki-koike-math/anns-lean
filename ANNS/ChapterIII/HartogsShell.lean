module

public import ANNS.ChapterIII.HartogsBand

/-! # ANNS III.2.147. Admissible radii above a variable sublevel set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open Complex Set Filter Metric Oka.Cauchy
open scoped Topology Classical
namespace ANNS.ChapterIII.Hartogs.Figure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set (E × ℂ)} {f : E × ℂ → ℂ} {D : Set E} {p : E × ℂ} {z : E} {w : ℂ}
    {r s R ρ σ : ℝ}

def level (q : E → ℝ) (p : E × ℂ) := q p.1 + ‖p.2‖^2
def sublevel (q : E → ℝ) (R : ℝ) := {p | level q p < R}

def rings {q : E → ℝ} (hq : Continuous q)
    (hu : ∀ p : E × ℂ, s < level q p → level q p < R → p ∈ U) : Band U where
  cut ρ := {z | s < q z + ρ^2 ∧ q z + ρ^2 < R ∧ 0 < ρ}
  opened ρ := by
    change IsOpen ({z | s < q z + ρ^2} ∩ ({z | q z + ρ^2 < R} ∩ {_z : E | 0 < ρ}))
    have h : Continuous (fun z => q z + ρ^2) := hq.add continuous_const
    exact (isOpen_lt continuous_const h).inter ((isOpen_lt h continuous_const).inter isOpen_const)
  inside ρ _ := by
    rintro ⟨z,w⟩ ⟨⟨h,h',_⟩,hw⟩
    have he : ‖w‖ = ρ := by simpa using hw
    apply hu
    · simpa only [level,he] using h
    simpa only [level,he] using h'
  between := by
    rintro ρ σ t z ⟨h,_,hρ⟩ ⟨_,h',_⟩ h₁ h₂
    have ht := hρ.trans_le h₁
    exact ⟨h.trans_le (by gcongr),lt_of_le_of_lt (by gcongr) h',ht⟩

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem rings_full {q : E → ℝ} (hq : Continuous q) (hs : s < R)
    (hu : ∀ p : E × ℂ, s < level q p → level q p < R → p ∈ U) :
    sublevel q R ⊆ (rings hq hu).disks := by
  intro p hp
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hs (show level q p < R from hp))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  have ht₀ : ‖p.2‖^2 < t - q p.1 := by unfold level at h₂; linarith
  have h₀ : 0 < t - q p.1 := lt_of_le_of_lt (_root_.sq_nonneg _) ht₀
  let ρ := Real.sqrt (t - q p.1)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr h₀
  have he : ρ^2 = t - q p.1 := Real.sq_sqrt h₀.le
  have he' : q p.1 + ρ^2 = t := by linarith
  refine ⟨ρ,⟨by rwa [he'],by rwa [he'],hρ⟩,?_⟩
  rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) hρ.le,he]
  exact ht₀

end ANNS.ChapterIII.Hartogs.Figure