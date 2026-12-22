module

public import ANNSUeda.ChapterV.Transverse
public import Mathlib.Geometry.Manifold.BumpFunction

/-! # ANNS V.4.6. Smoothness on the underlying real manifold. -/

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

theorem underlying_real (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ X := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have H := StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, ℂ × ℂ)) he he'
  exact ContDiffOn.restrict_scalars ℝ H.1

abbrev SmoothAt (f : X → ℝ) (p : X) :=
  ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ f p

abbrev SmoothOn (f : X → ℝ) (U : Set X) :=
  ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ f U

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem real_smooth {x : X} {f : X → ℂ}
    (hf : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f x) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ f x := by
  rw [contMDiffAt_iff] at hf ⊢
  exact ⟨hf.1,ContDiffWithinAt.restrict_scalars ℝ hf.2⟩

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem norm_smooth {x : X} {f : X → ℂ}
    (hf : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f x) (hx : f x ≠ 0) :
    SmoothAt (fun y => ‖f y‖) x := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) (f x) :=
    contDiffAt_id.norm ℝ hx
  exact (contMDiffAt_iff_contDiffAt.mpr h).comp x (real_smooth hf)

end
end ANNS.ChapterV
