module

public import ANNSUeda.ChapterV.SurfaceChart

/-! # ANNS V.4.6. Holomorphic changes of coordinates preserve the directional Levi tests. -/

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

def test (e : OpenPartialHomeomorph X E) (u : X → ℝ) (x : X) (v : E) : ℝ :=
  Δ (fun z : ℂ => u (e.symm (e x + z • v))) 0 / 4

omit [IsManifold I₂ ∞ X] in
theorem At.transfer (he : At e x) (hd : At d x) (hu : SmoothAt u x) (v : E) :
    ∃ w : E,(v ≠ 0 → w ≠ 0) ∧ test e u x v = test d u x w := by
  let l := ℒ (e x) v
  let g := (d ∘ e.symm) ∘ l
  let F := e ∘ d.symm
  have hl : l 0 = e x := by simp [l,Plurisubharmonic.line]
  have h0 : g 0 = d x := by simp only [g,Function.comp_apply,hl,e.left_inv he.mem]
  have ha := he.analytic hd v
  have hle : ∀ᶠ z in 𝓝 (0:ℂ),l z ∈ e.target :=
    (Plurisubharmonic.line_real (e x) v 0).continuousAt.eventually
      (e.open_target.mem_nhds (show l 0 ∈ e.target by rw [hl]; exact e.map_source he.mem))
  have hld : ∀ᶠ z in 𝓝 (0:ℂ),e.symm (l z) ∈ d.source := by
    have hc : ContinuousAt (e.symm ∘ l) 0 := by
      refine ContinuousAt.comp (f := l) (g := e.symm) ?_ (Plurisubharmonic.line_real _ _ _).continuousAt
      rw [hl]
      exact e.continuousAt_symm (e.map_source he.mem)
    apply hc.eventually
    exact d.open_source.mem_nhds (by rw [Function.comp_apply,hl,e.left_inv he.mem]; exact hd.mem)
  have hf : DifferentiableAt ℝ F (g 0) := by
    rw [h0]
    exact ((hd.change he).differentiableAt (by simp)).restrictScalars ℝ
  refine ⟨fderiv ℝ g 0 1,?_,?_⟩
  · intro hv
    apply velocity_ne_zero (g := g) (F := F) (y := e x) ha hf hv
    filter_upwards [hle,hld] with z hz hs
    change e (d.symm (d (e.symm (l z)))) = l z
    rw [d.left_inv hs,e.right_inv hz]
  · have hc : ContDiffAt ℝ 2 (u ∘ d.symm) (g 0) := by
      rw [h0]
      have hu' : SmoothAt u (d.symm (d x)) := by rwa [d.left_inv hd.mem]
      exact (hu'.comp _ hd.smooth).contDiffAt.of_le (by simp)
    have ht : (u ∘ e.symm) ∘ l =ᶠ[𝓝 0] (u ∘ d.symm) ∘ g := by
      filter_upwards [hld] with z hs
      exact congrArg u (d.left_inv hs).symm
    change Δ ((u ∘ e.symm) ∘ l) 0 / 4 =
      Δ ((u ∘ d.symm) ∘ ℒ (d x) (fderiv ℝ g 0 1)) 0 / 4
    rw [lap_eq ht,same_trace (g := g) ha hc,h0]

end Coordinates

end
end ANNS.ChapterV
