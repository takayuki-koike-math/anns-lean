module

public import ANNS.ChapterIII.NemirovskiWeights

/-! # ANNS III.2.191. Smooth primitives of the weights and compactly supported derivatives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Filter Function
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {ψ g : X → ℝ} {x y : X} {a b t : ℝ}
variable {V W U K M : Set X}
open Real (smoothTransition)
open MeasureTheory
variable {s r C : ℝ} {n : ℕ}

def profile (a : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..s, weight a n u

theorem profile_diff (a : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (profile a n) (weight a n s) s := by
  have c := (weight_smooth a n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem profile_deriv (a : ℝ) (n : ℕ) : deriv (profile a n) = weight a n :=
  funext fun s => (profile_diff a n s).deriv

theorem profile_smooth (a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (profile a n) := by
  have h : ContDiff ℝ (∞+1) (profile a n) := by
    rw [contDiff_succ_iff_deriv,profile_deriv]
    exact ⟨fun x => (profile_diff a n x).differentiableAt,by simp,weight_smooth a n⟩
  simpa using h

theorem profile_off (n : ℕ) (h : t ∉ Ioo (-a) 0) :
    deriv (profile a n) t = 0 := by
  rw [profile_deriv,weight_off h]

theorem profile_locally (n : ℕ) (h : t ∉ Icc (-a) 0) :
    ∀ᶠ s in 𝓝 t, deriv (profile a n) s = 0 := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with s hs
  exact profile_off n (fun v => hs (Ioo_subset_Icc_self v))

end ANNS.ChapterIII.Nemirovski
