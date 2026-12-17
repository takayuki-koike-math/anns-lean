module

public import ANNS.ChapterIII.HolomorphicAtlas

/-! # ANNS III.2.9. The complex differential in arbitrary source and target charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Chart

variable {a : Chart X} {b : Chart Y} {c : Chart Z} {x : X} {y : Y}
    {F : X → Y} {G : Y → Z}

def deriv (a : Chart X) (b : Chart Y) (F : X → Y) (x : X) :
    H a.dim →L[ℂ] H b.dim := fderiv ℂ (a.coord b F) (a.e x)

theorem deriv_comp (hg : RegularAt b c G (F x)) (hf : RegularAt a b F x)
    (ha : x ∈ a.e.source) (hb : F x ∈ b.e.source) :
    a.deriv c (G ∘ F) x = (b.deriv c G (F x)).comp (a.deriv b F x) := by
  have hs : coord a c (G ∘ F) =ᶠ[𝓝 (a.e x)] coord b c G ∘ coord a b F := by
    filter_upwards [(a.e.tendsto_symm ha).eventually
      (hf.1.eventually (b.e.eventually_left_inverse hb))] with z hz
    simp only [coord,Function.comp_apply,hz]
  have h : DifferentiableAt ℂ (coord b c G) (coord a b F (a.e x)) := by
    rw [coord_at ha]
    exact hg.2.differentiableAt
  rw [deriv,hs.fderiv_eq,fderiv_comp _ h hf.2.differentiableAt,coord_at ha]
  rfl

theorem deriv_id (ha : x ∈ a.e.source) :
    a.deriv a id x = ContinuousLinearMap.id ℂ _ := by
  have he : a.coord a id =ᶠ[𝓝 (a.e x)] id :=
    (a.e.open_target.eventually_mem (a.e.map_source ha)).mono fun _ hz ↦ a.e.right_inv hz
  rw [deriv,he.fderiv_eq,fderiv_id]

theorem deriv_congr {K : X → Y} (ha : x ∈ a.e.source) (he : F =ᶠ[𝓝 x] K) :
    a.deriv b F x = a.deriv b K x := by
  have hc : a.coord b F =ᶠ[𝓝 (a.e x)] a.coord b K :=
    ((a.e.tendsto_symm ha).eventually he).mono fun _ hz ↦ congrArg b.e hz
  exact hc.fderiv_eq

theorem deriv_left_inverse {K : Y → X} (hf : RegularAt a b F x)
    (hg : RegularAt b a K (F x)) (ha : x ∈ a.e.source) (hb : F x ∈ b.e.source)
    (h : K ∘ F =ᶠ[𝓝 x] id) :
    Function.LeftInverse (b.deriv a K (F x)) (a.deriv b F x) := by
  have he := deriv_comp hg hf ha hb
  rw [deriv_congr ha h,deriv_id ha] at he
  exact fun v ↦ DFunLike.congr_fun he.symm v

end Chart

end ANNS.ChapterIII.ComplexGeometry
