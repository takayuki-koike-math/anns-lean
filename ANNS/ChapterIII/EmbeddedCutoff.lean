module

public import ANNS.ChapterIII.EmbeddedBall

/-! # ANNS III.2.157. Smooth cutoffs on embedded balls, including overlapping singular charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support.Embedded

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}

open scoped Manifold
variable {K L : Set X} {q : X} {a : Patch A p} {r t c d : ℝ}
variable {w : X → ℝ}

namespace Ball
variable (b : Ball A)

def profile : ContDiffBump b.center :=
  ⟨b.r/4,b.r/2,by linarith [b.pos],by linarith [b.pos]⟩

def cutoff (x : X) : ℝ := if x ∈ b.a.base then b.profile (b.a.j x) else 0

theorem nonneg (x : X) : 0 ≤ b.cutoff x := by
  unfold cutoff
  split
  · exact b.profile.nonneg
  exact le_rfl

theorem one : b.cutoff b.p = 1 := by
  rw [cutoff,ite_eq_left b.a.mem]
  exact b.profile.one_of_mem_closedBall (mem_closedBall_self b.profile.rIn_pos.le)

theorem localized (x : X) (h : b.cutoff x ≠ 0) : x ∈ b.dom := by
  by_cases e : x ∈ b.a.base
  · rw [cutoff,ite_eq_left e] at h
    have i : b.a.j x ∈ Function.support b.profile := h
    rw [b.profile.support_eq] at i
    exact ⟨e,ball_subset_ball (show b.profile.rOut ≤ b.r by
      change b.r / 2 ≤ b.r; linarith [b.pos]) i⟩
  exact (h (ite_eq_right e)).elim

variable [T2Space X]

theorem zero_near (j : q ∉ b.a.base) : b.cutoff =ᶠ[𝓝 q] fun _ => 0 := by
  have m : q ∉ b.outer := fun x => j x.1
  filter_upwards [b.compact.isClosed.isOpen_compl.mem_nhds m] with y hy
  exact by_contra fun k => hy (b.subset (b.localized y k))

omit [T2Space X] in
theorem within (j : q ∈ b.a.base) : CkAt A 2 b.cutoff q := by
  refine ⟨focus b.a j,univ,b.profile,isOpen_univ,mem_univ _,b.profile.contDiff.contDiffOn,?_⟩
  filter_upwards [b.a.base.isOpen.mem_nhds j] with y hy
  exact ite_eq_left hy

theorem continuous : Continuous b.cutoff := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases j : x ∈ b.a.base
  · exact CkAt.cont (b.within j)
  exact continuousAt_const.congr (b.zero_near j).symm

/-- One ambient representative even across the edge of the other chart. -/
theorem lift (d : Ball A) :
    ∃ g : H b.a.dim → ℝ, ContDiff ℝ 2 g ∧ ∀ x ∈ b.outer, d.cutoff x = g (b.a.j x) := by
  apply extension b.compact (fun _ h => h.1)
  intro x hx
  by_cases j : x ∈ d.a.base
  · exact d.within j
  exact ⟨focus b.a hx.1,univ,fun _ => 0,isOpen_univ,mem_univ _,contDiffOn_const,d.zero_near j⟩

end Ball

end ANNS.ChapterIII.Bumping.Support.Embedded
