module

public import ANNSUeda.Suspension.AnnularGluing

/-! # ANNS IV.7. A full neighbourhood of the compact leaf with exactly the two charts of (309). -/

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
variable {ε : ℝ} {ζ ξ : ℂ}

theorem annular_cover (he : S.Narrow ε) (t : Torus) :
    t ∈ S.projection '' S.innerA ∪ S.projection '' collar ε := by
  obtain ⟨z,hz,hl,hr⟩ := S.fundamental t
  rcases hl.eq_or_lt with hp|hp
  · have h1 : ‖cyl z‖ = 1 := by rw [cyl_norm,← hp,mul_zero,Real.exp_zero]
    exact .inr ⟨cyl z,⟨by rw [h1];linarith [he.1],by rw [h1];linarith [he.1]⟩,
      (S.proj_cyl z).trans hz⟩
  · refine .inl ⟨cyl (z-S.τ),?_,?_⟩
    · rw [S.cyl_inner,Complex.sub_im]
      constructor <;> linarith
    · rw [S.proj_cyl,map_sub,S.tau,sub_zero,hz]

def AChart := S.annChart S.thinA S.f.open_source (Subset.refl _)
def BChart (he : S.Narrow ε) := S.annChart (S.thinB he) S.U₁_open
  (show S.U₁ ⊆ S.f.source from inter_subset_left)

def annularNeighborhood (he : S.Narrow ε) :=
  S.AChart.source ∪ (S.BChart he).source

theorem annular_open (he : S.Narrow ε) : IsOpen (S.annularNeighborhood he) :=
  S.AChart.open_source.union (S.BChart he).open_source

theorem annular_zero {D : Set ℂ} (h : S.Thin D) (hz : ζ ∈ D) :
    S.annPoint (ζ,0) = S.zeroSection (S.projection ζ) :=
  (S.point_zero (h.inside _ hz)).trans (congrArg S.zeroSection (S.proj_sheet ζ))

theorem annular_near (he : S.Narrow ε) : S.center ⊆ S.annularNeighborhood he := by
  rintro _ ⟨t,rfl⟩
  rcases S.annular_cover he t with ⟨ζ,hζ,rfl⟩|⟨ζ,hζ,rfl⟩
  · exact .inl ⟨(ζ,0),⟨hζ,S.germ.zero⟩,S.annular_zero S.thinA hζ⟩
  · exact .inr ⟨(ζ,0),⟨hζ,S.U₁_zero⟩,S.annular_zero (S.thinB he) hζ⟩

theorem annular_charts (he : S.Narrow ε) :
    S.AChart.target = S.innerA ×ˢ S.U₀ ∧ (S.BChart he).target = collar ε ×ˢ S.U₁ ∧
      IsOpen (S.annularNeighborhood he) ∧ S.center ⊆ S.annularNeighborhood he ∧
      ∀ p ∈ S.AChart.target, ∀ q ∈ (S.BChart he).target,
        S.AChart.symm p = (S.BChart he).symm q ↔
          (‖q.1‖ < 1 ∧ p = q) ∨ (1 < ‖q.1‖ ∧ p = (q.1 / S.annularRatio,S.f q.2)) :=
  ⟨rfl,rfl,S.annular_open he,S.annular_near he,fun _ hp _ hq => S.formula_309 he hp hq⟩

end Data

end
end ANNS.ChapterIV.Suspension
