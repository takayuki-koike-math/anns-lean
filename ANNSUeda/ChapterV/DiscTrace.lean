module

public import ANNSUeda.ChapterV.SurfaceGrowth
public import ANNS.ChapterIII.DiscLeviForm

/-! # ANNS V.4.6. The Levi trace of any parametrized holomorphic disc on a surface. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIII
open scoped Laplacian
namespace Coordinates
open Jet Cartan.Boundary
local notation "E" => ℂ × ℂ
local notation "ℒ" => Plurisubharmonic.line

/-- The disc can be singular. Only the velocity contributes to the trace. -/
theorem same_trace {g : ℂ → E} {f : E → ℝ}
    (hg : AnalyticAt ℂ g 0) (hf : ContDiffAt ℝ 2 f (g 0)) :
    Δ (f ∘ g) 0 = Δ (f ∘ ℒ (g 0) (fderiv ℝ g 0 1)) 0 := by
  have h := hg.harmonicAt
  have hl : ℒ (g 0) (fderiv ℝ g 0 1) 0 = g 0 := by
    simp [Plurisubharmonic.line]
  have hc : ContDiffAt ℝ 2 f (ℒ (g 0) (fderiv ℝ g 0 1) 0) := by rwa [hl]
  have hz : sndD g 0 1 1 + sndD g 0 Complex.I Complex.I = 0 :=
    (laplacian_pair g 0).symm.trans h.2.self_of_nhds
  have hi : fderiv ℝ g 0 Complex.I = Complex.I • (fderiv ℝ g 0 1) := by
    rw [hg.differentiableAt.fderiv_restrictScalars ℝ]
    change fderiv ℂ g 0 Complex.I = Complex.I • (fderiv ℂ g 0 1)
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [Plurisubharmonic.lap_line hc,hl,laplacian_pair,sndD_comp hf h.1,sndD_comp hf h.1,
    hi,add_add_add_comm,← map_add,hz,map_zero,zero_add]

theorem velocity_ne_zero {g : ℂ → E} {F : E → E} {y v : E}
    (hg : AnalyticAt ℂ g 0) (hf : DifferentiableAt ℝ F (g 0)) (hv : v ≠ 0)
    (he : F ∘ g =ᶠ[𝓝 0] ℒ y v) : fderiv ℝ g 0 1 ≠ 0 := by
  have heq : fderiv ℝ (F ∘ g) 0 = fderiv ℝ (ℒ y v) 0 := he.fderiv_eq
  rw [fderiv_comp 0 hf (hg.differentiableAt.restrictScalars ℝ),
    (Plurisubharmonic.line_deriv _ _ _).fderiv] at heq
  have h := DFunLike.congr_fun heq (1:ℂ)
  change fderiv ℝ F (g 0) (fderiv ℝ g 0 1) = (1:ℂ) • v at h
  intro hz
  rw [hz,map_zero,one_smul] at h
  exact hv h.symm

end Coordinates

end
end ANNS.ChapterV
