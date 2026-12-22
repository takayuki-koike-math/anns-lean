module

public import ANNSUeda.ChapterV.ChartTrace
public import ANNSUeda.ChapterV.OneEquation

/-! # ANNS V.4.6. Assemble local Levi inequalities from adapted coordinates. -/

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

omit [IsManifold I₂ ∞ X] in
theorem of_open (hx : x ∈ e.source)
    (he : ContMDiffOn I₂ I₂ ∞ e e.source)
    (hi : ContMDiffOn I₂ I₂ ∞ e.symm e.target) : At e x :=
  ⟨hx,he.contMDiffAt (e.open_source.mem_nhds hx),
    hi.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))⟩

omit [IsManifold I₂ ∞ X] in
theorem At.smoothAt (he : At e x) (hu : ContDiffAt ℝ ∞ (u ∘ e.symm) (e x)) :
    SmoothAt u x := by
  have h : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e x := by
    have hh := he.forward
    rw [contMDiffAt_iff] at hh ⊢
    exact ⟨hh.1,ContDiffWithinAt.restrict_scalars ℝ hh.2⟩
  apply ((contMDiffAt_iff_contDiffAt.mpr hu).comp x h).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds he.mem] with y hy
  exact congrArg u (e.left_inv hy).symm

theorem At.positive (he : At e x) (hu : SmoothAt u x)
    (h : ∀ v : E,v ≠ 0 → 0 < test e u x v) :
    ∀ v : E,v ≠ 0 → 0 < levi u x v := by
  intro v hv
  obtain ⟨w,hw,heq⟩ := (atlas x).transfer he hu v
  exact lt_of_lt_of_eq (h w (hw hv)) heq.symm

theorem At.negative (he : At e x) (hu : SmoothAt u x)
    (h : ∃ v : E,test e u x v < 0) : ∃ v : E,levi u x v < 0 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,_,heq⟩ := he.transfer (atlas x) hu v
  exact ⟨w,lt_of_eq_of_lt heq.symm hv⟩

theorem strong {U : Set X}
    (h : ∀ x ∈ U,∃ e : OpenPartialHomeomorph X E,
      At e x ∧ ContDiffAt ℝ ∞ (u ∘ e.symm) (e x) ∧ ∀ v : E,v ≠ 0 → 0 < test e u x v) :
    Strong U u := by
  constructor
  · intro x hx
    obtain ⟨e,he,hu,_⟩ := h x hx
    exact (he.smoothAt hu).contMDiffWithinAt
  · intro x hx
    obtain ⟨e,he,hu,hp⟩ := h x hx
    exact he.positive (he.smoothAt hu) hp

theorem negative {U : Set X}
    (h : ∀ x ∈ U,∃ e : OpenPartialHomeomorph X E,
      At e x ∧ ContDiffAt ℝ ∞ (u ∘ e.symm) (e x) ∧ ∃ v : E,test e u x v < 0) :
    Negative U u := by
  constructor
  · intro x hx
    obtain ⟨e,he,hu,_⟩ := h x hx
    exact (he.smoothAt hu).contMDiffWithinAt
  · intro x hx
    obtain ⟨e,he,hu,hn⟩ := h x hx
    exact he.negative (he.smoothAt hu) hn

end Coordinates

end
end ANNS.ChapterV
