module

public import ANNS.ChapterIII.BumpCutoff
public import ANNS.ChapterIII.BumpRestriction

/-! # ANNS III.2.158. Simultaneous local Stein tests and their stability -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1160000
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

/-- A common defining function is needed only as a germ along the frontier.
    In particular the zero set need not be a regular hypersurface here. -/
def Defines (A : Functions X) (v : X → ℝ) (U : Opens X) : Prop :=
  ∀ x ∈ frontier (U : Set X), v x = 0 ∧ CkStrictAt A 2 v x ∧
    ∀ᶠ y in 𝓝 x, y ∈ U ↔ v y < 0

structure Site (A : Functions X) where
  b : Region A
  B : Hess b.a.dim

namespace Site
variable (s : Site A)

abbrev dom := s.b.dom
abbrev outer := s.b.outer
abbrev bump := s.b.cutoff
abbrev Good (v : X → ℝ) := s.b.Good v s.B

def Describes (v : X → ℝ) (U : Opens X) : Prop :=
  ∀ x ∈ s.dom, x ∈ U ↔ v x < 0

theorem stein (d : s.Good v) (e : s.Describes v U) : SteinOpen A (U ⊓ s.dom) := by
  rw [inf_comm]
  exact s.b.slice d 0 e

theorem prepare (d : Coordinates A) (l : Defines A v U)
    (x : X) (hx : x ∈ frontier (U : Set X)) (j : x ∈ W) :
    ∃ s : Site A, s.Good v ∧ s.Describes v U ∧ s.outer ⊆ W ∧ s.bump x = 1 := by
  obtain ⟨a,h⟩ := d x
  obtain ⟨_,p,e⟩ := l x hx
  obtain ⟨c,r⟩ := a.strict_coord h p
  have m := (positive_near c r).and
    ((a.e.open_target.eventually_mem (a.e.map_source h)).and
      ((a.e.tendsto_symm h).eventually (e.and (W.isOpen.eventually_mem j))))
  obtain ⟨t,g,o⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  let b : Region A := ⟨a,a.e x,t,g,fun _ hz => (o hz).2.1⟩
  refine ⟨⟨b,hessian (v ∘ a.e.symm) (a.e x)⟩,fun _ hz => (o hz).1,?_,?_,?_⟩
  · intro y hy
    have i : a.e y ∈ closedBall (a.e x) t := ball_subset_closedBall hy.2
    simpa only [a.e.left_inv hy.1] using (o i).2.2.1
  · rintro _ ⟨z,hz,rfl⟩
    exact (o hz).2.2.2
  · have u : b.cutoff (a.e.symm (a.e x)) = 1 := b.center
    rwa [a.e.left_inv h] at u

theorem perturb (d : s.Good v) (g : X → ℝ) (p : ∀ x, CkAt A 2 g x) :
    ∀ᶠ t : ℝ in 𝓝 0, s.Good (fun x => v x - t * g x) := by
  have i (z) (hz : z ∈ closedBall s.b.c s.b.r) : ContDiffAt ℝ 2 (s.b.pull g) z := by
    have j := s.b.inside hz
    have l := s.b.a.smooth_coord (s.b.a.e.map_target j) (p _)
    rwa [s.b.a.e.right_inv j] at l
  obtain ⟨ε,h,k⟩ := PositiveOn.perturb d (isCompact_closedBall _ _) i
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h] with t ht
  exact k t (by simpa [Metric.mem_ball,Real.dist_eq] using ht)

end Site

end ANNS.ChapterIII.Bumping.Support

