module

public import ANNS.ChapterIII.BumpIntermediate

/-! # ANNS III.2.158. The boundary equation in arbitrary admissible coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1330000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
variable {D₀ : (X → ℝ) → Prop}
variable {a : Coordinate A} {s : Site A} {K : Set X}

theorem Coordinate.transition {b : Coordinate A} (m : p ∈ a.e.source) (n : p ∈ b.e.source) :
    AnalyticAt ℂ (b.e ∘ a.e.symm) (a.e p) := by
  obtain ⟨F,d,l⟩ := (a.patch m).change (b.patch n)
  refine d.congr ?_
  filter_upwards [(a.e.tendsto_symm m).eventually l,
    a.e.eventually_right_inverse (a.e.map_source m)] with z hz r
  exact (hz.trans (congrArg F r)).symm

theorem Regular.in_chart (g : Regular A v p) (d : Smooth A v) (i : p ∈ a.e.source) :
    fderiv ℝ (v ∘ a.e.symm) (a.e p) ≠ 0 := by
  obtain ⟨b,m,h⟩ := g
  let F := a.e ∘ b.e.symm
  have q := Coordinate.transition (a := b) (b := a) m i
  have r : F (b.e p) = a.e p := by simp only [F,Function.comp_apply,b.e.left_inv m]
  have w : v ∘ b.e.symm =ᶠ[𝓝 (b.e p)] (v ∘ a.e.symm) ∘ F := by
    filter_upwards [(b.e.tendsto_symm m).eventually (a.e.eventually_left_inverse i)] with z hz
    exact congrArg v hz.symm
  have l : DifferentiableAt ℝ (v ∘ a.e.symm) (F (b.e p)) := by
    rw [r]
    exact (d.at_source (a := a) i).differentiableAt (by simp)
  intro e
  apply h
  rw [w.fderiv_eq,fderiv_comp _ l (q.restrictScalars (𝕜 := ℝ)).differentiableAt,r,e,
    ContinuousLinearMap.zero_comp]

/-- The strict defining equation works in every admissible chart at the point. -/
theorem StrictDefiner.definer (b : StrictDefiner A v U) (hx : p ∈ frontier (U : Set X))
    (m : p ∈ a.e.source) : a.Definer U p (v ∘ a.e.symm) := by
  obtain ⟨_,_,e⟩ := b.defines _ hx
  refine ⟨m,⟨?_,?_,?_,(b.regular _ hx).in_chart b.smooth m⟩,?_⟩
  · change a.e.symm (a.e p) ∈ frontier (U : Set X)
    rwa [a.e.left_inv m]
  · filter_upwards [a.e.open_target.mem_nhds (a.e.map_source m)] with y hy
    exact b.smooth a _ hy
  · filter_upwards [(a.e.tendsto_symm m).eventually e.eventually_nhds,
      (a.e.tendsto_symm m).eventually (b.smooth.regular_open.eventually_mem (b.regular _ hx))]
      with z hz rz
    exact ⟨fun hy => (b.defines _ hy).1,fun hy => frontier_regular rz hy hz⟩
  filter_upwards [e,a.e.eventually_left_inverse m] with y hy h
  simpa only [Function.comp_apply,h] using hy

end ANNS.ChapterIII.Bumping.Support
