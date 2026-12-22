module

public import ANNS.ChapterIII.EmbeddedStep
public import ANNS.ChapterIII.BumpPassage

/-! # ANNS III.2.157. Covering a compact band by finitely many embedded supports -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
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

open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
variable {s : Ball A} {c d t ε : ℝ} {w u : X → ℝ}
variable {I : Type} {P : I → Ball A} {V : Opens X}

/-- A fixed family for an interval of levels. The modified potentials
    need only have positive representatives on these finitely many charts. -/
structure Valid (P : I → Ball A) (c d : ℝ) (v : X → ℝ) : Prop where
  cont : Continuous v
  exhausts : Exhausts v
  good : ∀ i, (P i).Good v
  covers : ∀ x, v x ∈ Icc c d → ∃ i, 0 < (P i).cutoff x

theorem choose_band [T2Space X] (k : Continuous v) (e : Exhausts v)
    (f : CkStrictOn A 2 v (v ⁻¹' Icc c d)) :
    ∃ (J : Type) (_ : Finite J) (P : J → Ball A), Valid P c d v := by
  let K := v ⁻¹' Icc c d
  choose S g t using fun x : K => Ball.at_strict (f x x.property)
  obtain ⟨L,r⟩ := (compact_band k e c d).elim_finite_subcover
    (fun x => {y | 0 < (S x).cutoff y})
    (fun x => isOpen_lt continuous_const (S x).continuous)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,show 0 < (S ⟨x,hx⟩).cutoff x from
      (t ⟨x,hx⟩).symm ▸ zero_lt_one⟩)
  refine ⟨↥L,inferInstance,fun j => S j.val,k,e,fun j => g j.val,?_⟩
  intro x hx
  obtain ⟨j,hj,u⟩ := mem_iUnion₂.mp (r hx)
  exact ⟨⟨j,hj⟩,u⟩

namespace Valid
variable (h : Valid P c d v)

include h in
theorem perturb [T2Space X] [Finite I] (j : I) :
    ∃ ε : ℝ, 0 < ε ∧ Valid P c d (lower (P j) ε v) := by
  have q : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, (P i).Good (lower (P j) ε v) :=
    eventually_all.mpr fun i => (h.good i).perturb (P j)
  obtain ⟨ε,t,g⟩ := (Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε)
    (q.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε,t,lower_continuous _ _ h.cont,lower_exhausts _ _ h.exhausts,g,?_⟩
  intro x hx
  rcases ((P j).nonneg x).eq_or_lt with r|r
  · apply h.covers
    simpa only [lower,← r,mul_zero,sub_zero] using hx
  exact ⟨j,r⟩

theorem locally_stein (i : t ∈ Icc c d) : LocallyStein A (sublevel h.cont t) := by
  intro x hx
  have y : v x = t := frontier_lt_subset_eq h.cont continuous_const hx
  obtain ⟨j,l⟩ := h.covers x (y.symm ▸ i)
  refine ⟨(P j).dom,(P j).localized _ l.ne',?_⟩
  rw [inf_comm]
  exact (h.good j).stein h.cont t

end Valid

/-- Finite sequence with validity at every intermediate step. -/
inductive Steps (P : I → Ball A) (c d : ℝ) (v : X → ℝ) : (X → ℝ) → Prop where
  | start : Steps P c d v v
  | step {u : X → ℝ} : Steps P c d v u → ∀ (j : I) {ε : ℝ}, 0 < ε →
      Valid P c d (lower (P j) ε u) → Steps P c d v (lower (P j) ε u)

theorem Steps.valid (r : Steps P c d v w) (h : Valid P c d v) : Valid P c d w := by
  cases r with
  | start => exact h
  | step _ _ _ q => exact q

theorem Steps.le (r : Steps P c d v w) : w ≤ v := by
  induction r with
  | start => exact le_rfl
  | step _ _ t _ ih => exact (lower_le _ t.le _).trans ih

theorem Steps.bumped (r : Steps P c d v w) (h : Valid P c d v) (t : ℝ) :
    Bumped A (sublevel h.cont t) (sublevel (r.valid h).cont t) := by
  induction r with
  | start => exact .refl _
  | step r j t q ih =>
    have a := r.valid h
    exact ih.trans (lower_bumped t a.cont q.cont (a.good j) (q.good j) _)

end ANNS.ChapterIII.Bumping.Support.Embedded
