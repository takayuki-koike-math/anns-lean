module

public import ANNSUeda.ChapterV.DiscTrace

/-! # ANNS V.4.6. Local changes between arbitrary holomorphic coordinates and the atlas. -/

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
namespace Coordinates
open Jet Cartan.Boundary
local notation "E" => ℂ × ℂ
local notation "ℒ" => Plurisubharmonic.line
variable {x : X} {d e : OpenPartialHomeomorph X E}
local notation "I₂" => 𝓘(ℂ, ℂ × ℂ)

/-- Chart data only at the point where the test is applied. -/
structure At (e : OpenPartialHomeomorph X E) (x : X) : Prop where
  mem : x ∈ e.source
  forward : ContMDiffAt I₂ I₂ ∞ e x
  backward : ContMDiffAt I₂ I₂ ∞ e.symm (e x)

theorem atlas (x : X) : At (chartAt E x) x :=
  ⟨mem_chart_source _ _,
   contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds (mem_chart_source _ _)),
   contMDiffOn_chart_symm.contMDiffAt
    ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source (mem_chart_source _ _)))⟩

omit [IsManifold I₂ ∞ X] in
theorem At.change (he : At e x) (hd : At d x) :
    ContDiffAt ℂ ∞ (d ∘ e.symm) (e x) := by
  have hf : ContMDiffAt I₂ I₂ ∞ d (e.symm (e x)) := by
    rw [e.left_inv he.mem]
    exact hd.forward
  exact (hf.comp _ he.backward).contDiffAt

omit [IsManifold I₂ ∞ X] in
theorem At.smooth (he : At e x) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e.symm (e x) := by
  have h := he.backward
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,ContDiffWithinAt.restrict_scalars ℝ h.2⟩

omit [IsManifold I₂ ∞ X] in
theorem At.analytic (he : At e x) (hd : At d x) (v : E) :
    AnalyticAt ℂ ((d ∘ e.symm) ∘ ℒ (e x) v) 0 := by
  have hs : ContDiffAt ℂ ∞ (d ∘ e.symm) (ℒ (e x) v 0) := by
    simpa [Plurisubharmonic.line] using he.change hd
  have hl : ContDiff ℂ ∞ (ℒ (e x) v) := contDiff_const.add (contDiff_id.smul contDiff_const)
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  exact ((hs.comp 0 hl.contDiffAt).of_le (by simp : (1:ℕ∞ω) ≤ ∞) |>.eventually (by simp)).mono
    fun _ hy => hy.differentiableAt (by simp)

theorem lap_eq {f g : ℂ → ℝ} (h : f =ᶠ[𝓝 0] g) : Δ f 0 = Δ g 0 := by
  have h' : fderiv ℝ f =ᶠ[𝓝 0] fderiv ℝ g := h.fderiv
  rw [laplacian_pair,laplacian_pair]
  simp only [sndD,h'.fderiv_eq]

end Coordinates

end
end ANNS.ChapterV
