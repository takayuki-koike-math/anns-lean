module

public import ANNS.ChapterIII.KazamaEulerGraph

/-! # ANNS III.2.203. The image of the Euler derivative modulo the rotation difference -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 970000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Euler

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology UniformConvergence
variable {u z : ℂ} {θ : ℝ} {n : ℕ} {U : Opens ℂ}

def weighted : Space U →ₗ[ℂ] Space U where
  toFun f := make (U:=U) (f:=fun z => z * deriv (writeFn f) z)
    (fun z hz => analyticAt_id.mul ((analytic f z hz).deriv))
  map_add' f g := values_ext fun z => map_add (atPoint z) f g
  map_smul' c f := values_ext fun z => map_smul (atPoint z) c f

theorem weighted_apply (f : Space U) (x : U) :
    values U (weighted f) x = x.val * deriv (writeFn f) x.val := rfl

theorem mem_range_iff (p : stable u starPlane) (f : Space starPlane) :
    weighted f ∈ (operator p).range ↔ ∃ b, Solves p f b := by
  constructor
  · rintro ⟨b,e⟩
    exact ⟨b,fun z => congrArg (eval z) e⟩
  rintro ⟨b,e⟩
  exact ⟨b,values_ext e⟩

theorem out_of_range (p : stable u starPlane) (hu : ‖u‖ = 1) (k : Nonresonant u)
    (d : ¬ Bound u) : ∃ f : Space starPlane, weighted f ∉ (operator p).range := by
  obtain ⟨f,hf⟩ := unsolvable p hu k d
  refine ⟨f,?_⟩
  rw [mem_range_iff]
  exact not_exists.mpr hf

end ANNS.ChapterIII.Kazama.Euler
