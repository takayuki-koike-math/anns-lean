module

public import ANNS.ChapterIII.BumpBall
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # ANNS III.2.158. Smooth cutoffs with compact support in a coordinate ball -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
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

namespace Region
variable (b : Region A)

def profile : ContDiffBump b.c :=
  ⟨b.r / 4,b.r / 2,by linarith [b.pos],by linarith [b.pos]⟩

def cutoff (x : X) : ℝ := if x ∈ b.a.e.source then b.profile (b.a.e x) else 0

theorem nonneg (x : X) : 0 ≤ b.cutoff x := by
  unfold cutoff
  split
  · exact b.profile.nonneg
  exact le_rfl

theorem center : b.cutoff (b.a.e.symm b.c) = 1 := by
  have m := b.inside (mem_closedBall_self b.pos.le)
  rw [cutoff,ite_eq_left (b.a.e.map_target m),b.a.e.right_inv m]
  exact b.profile.one_of_mem_closedBall (mem_closedBall_self b.profile.rIn_pos.le)

theorem localized (x : X) (h : b.cutoff x ≠ 0) : x ∈ b.dom := by
  by_cases e : x ∈ b.a.e.source
  · rw [cutoff,ite_eq_left e] at h
    have i : b.a.e x ∈ Function.support b.profile := h
    rw [b.profile.support_eq] at i
    exact ⟨e,ball_subset_ball (show b.profile.rOut ≤ b.r by
      change b.r / 2 ≤ b.r; linarith [b.pos]) i⟩
  exact (h (ite_eq_right e)).elim

theorem smooth [T2Space X] (a : Coordinates A) (x : X) : CkAt A ∞ b.cutoff x := by
  by_cases i : x ∈ b.a.e.source
  · refine ⟨b.a.patch i,univ,b.profile,isOpen_univ,mem_univ _,b.profile.contDiff.contDiffOn,?_⟩
    filter_upwards [b.a.e.open_source.mem_nhds i] with y hy
    exact ite_eq_left hy
  have m : x ∉ b.outer := by
    rintro ⟨z,hz,rfl⟩
    exact i (b.a.e.map_target (b.inside hz))
  obtain ⟨d,l⟩ := a x
  refine ⟨d.patch l,univ,fun _ => 0,isOpen_univ,mem_univ _,contDiffOn_const,?_⟩
  filter_upwards [b.compact.isClosed.isOpen_compl.mem_nhds m] with y hy
  exact by_contra fun k => hy (b.subset (b.localized y k))

theorem continuous [T2Space X] (a : Coordinates A) : Continuous b.cutoff := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨d,S,w,o,l,r,e⟩ := b.smooth a x
  exact ((r.continuousOn.continuousAt (o.mem_nhds l)).comp d.continuousAt).congr e.symm

theorem smooth_two [T2Space X] (a : Coordinates A) (x : X) : CkAt A 2 b.cutoff x := by
  obtain ⟨d,S,w,o,l,r,e⟩ := b.smooth a x
  exact ⟨d,S,w,o,l,r.of_le (by norm_num),e⟩

end Region

end ANNS.ChapterIII.Bumping.Support
