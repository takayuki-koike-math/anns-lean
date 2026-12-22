module

public import ANNS.ChapterIII.BumpTransition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # ANNS III.2.158. Smoothness on open coordinate neighbourhoods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a b : Coordinate A}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {z : E} {f : E → F} {g : F → G}

/-- A C∞ germ on an open set. In the infinite order case smoothness
    at each nearby point is retained explicitly. -/
abbrev Germ (f : E → F) (z : E) : Prop := Defining.Near ⊤ f z

namespace Germ

theorem smooth (h : Germ f z) : ContDiffAt ℝ ∞ f z := h.self_of_nhds
theorem cont (h : Germ f z) : ContinuousAt f z := h.smooth.continuousAt
theorem diff (h : Germ f z) : DifferentiableAt ℝ f z := h.smooth.differentiableAt (by simp)

theorem of_smooth (h : ContDiff ℝ ∞ f) : Germ f z :=
  Eventually.of_forall fun _ => h.contDiffAt

theorem congr {q : E → F} (h : Germ f z) (e : q =ᶠ[𝓝 z] f) : Germ q z := by
  filter_upwards [h,e.eventuallyEq_nhds] with y hy ey
  exact ContDiffAt.congr_of_eventuallyEq hy ey

theorem comp (l : Germ g (f z)) (m : Germ f z) : Germ (g ∘ f) z := by
  filter_upwards [m,m.cont.eventually l] with y hy ey
  exact ContDiffAt.comp y ey hy

theorem comp_eq {w : F} (l : Germ g w) (m : Germ f z) (e : f z = w) : Germ (g ∘ f) z :=
  (show Germ g (f z) from e.symm ▸ l).comp m

theorem pair {q : E → G} (l : Germ f z) (m : Germ q z) :
    Germ (fun x => (f x,q x)) z := by
  filter_upwards [l,m] with y hy ey
  exact ContDiffAt.prodMk hy ey

theorem transition (i : p ∈ a.e.source) (j : p ∈ b.e.source) :
    Germ (b.e ∘ a.e.symm) (a.e p) := by
  filter_upwards [(Coordinate.transition i j).eventually_analyticAt] with z hz
  exact (hz.restrictScalars (𝕜 := ℝ)).contDiffAt

theorem scalar (h : Smooth A v) (i : p ∈ a.e.source) :
    Germ (v ∘ a.e.symm) (a.e p) := by
  filter_upwards [a.e.open_target.mem_nhds (a.e.map_source i)] with y hy
  exact h _ _ hy

end Germ

end ANNS.ChapterIII.Bumping.Collar
