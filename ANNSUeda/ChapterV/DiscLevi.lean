module

public import ANNSUeda.ChapterV.ChartTrace

/-! # ANNS V.4.6. Levi form and Laplacian of arbitrary, possibly ramified discs. -/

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

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}
open ANNS.ChapterIII
open scoped Laplacian
open Jet Cartan.Boundary
local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ, ℂ × ℂ)
variable {D : Set ℂ} {g : ℂ → X} {z : ℂ} {U : Set X}

namespace Coordinates
local notation "ℒ" => Plurisubharmonic.line

theorem trace_at {z : ℂ} {g : ℂ → E} {f : E → ℝ}
    (hg : AnalyticAt ℂ g z) (hf : ContDiffAt ℝ 2 f (g z)) :
    Δ (f ∘ g) z = Δ (f ∘ ℒ (g z) (fderiv ℝ g z 1)) 0 := by
  have h := hg.harmonicAt
  have hl : ℒ (g z) (fderiv ℝ g z 1) 0 = g z := by
    simp [Plurisubharmonic.line]
  have hc : ContDiffAt ℝ 2 f (ℒ (g z) (fderiv ℝ g z 1) 0) := by rwa [hl]
  have hz : sndD g z 1 1 + sndD g z Complex.I Complex.I = 0 :=
    (laplacian_pair g z).symm.trans h.2.self_of_nhds
  have hi : fderiv ℝ g z Complex.I = Complex.I • (fderiv ℝ g z 1) := by
    rw [hg.differentiableAt.fderiv_restrictScalars ℝ]
    change fderiv ℂ g z Complex.I = Complex.I • (fderiv ℂ g z 1)
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [Plurisubharmonic.lap_line hc,hl,laplacian_pair,sndD_comp hf h.1,sndD_comp hf h.1,
    hi,add_add_add_comm,← map_add,hz,map_zero,zero_add]

end Coordinates

/-- The velocity in the chosen chart at the image of the marked point. -/
def discVelocity (g : ℂ → X) (z : ℂ) : E :=
  fderiv ℝ (chartAt E (g z) ∘ g) z 1

theorem disc_laplacian (hu : SmoothAt u (g z)) (hg : ContMDiffAt 𝓘(ℂ) I₂ ∞ g z) :
    Δ (u ∘ g) z / 4 = levi u (g z) (discVelocity g z) := by
  let e := chartAt E (g z)
  have ha : Coordinates.At e (g z) := Coordinates.atlas (g z)
  have hd : ContDiffAt ℂ ∞ (e ∘ g) z := (ha.forward.comp z hg).contDiffAt
  have hh : AnalyticAt ℂ (e ∘ g) z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact ((hd.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have hc : ContDiffAt ℝ 2 (u ∘ e.symm) ((e ∘ g) z) := by
    have hu' : SmoothAt u (e.symm (e (g z))) := by rwa [e.left_inv ha.mem]
    exact (hu'.comp _ ha.smooth).contDiffAt.of_le (by simp)
  have he : u ∘ g =ᶠ[𝓝 z] (u ∘ e.symm) ∘ (e ∘ g) := by
    filter_upwards [hg.continuousAt.eventually (e.open_source.mem_nhds ha.mem)] with y hy
    exact congrArg u (e.left_inv hy).symm
  have hl : Δ (u ∘ g) z = Δ ((u ∘ e.symm) ∘ (e ∘ g)) z := by
    rw [laplacian_pair,laplacian_pair]
    simp only [sndD,he.fderiv.fderiv_eq]
  rw [hl,Coordinates.trace_at hh hc]
  rfl

end
end ANNS.ChapterV
