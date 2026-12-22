module

public import ANNS.ChapterIII.BumpRungeUnion

/-! # ANNS III.2.181. Approximation across arbitrary compact intervals of critical values -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}
variable {v₀ : X → ℝ}
open Metric
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (p : Atlas A)
include p

theorem passage_approximates (l : Coordinates A) (r : Passage A U V) :
    Approximates A U V := by
  induction r with
  | refl => exact .refl _ _
  | @step U V v w s u i _ _ f z =>
    have k : U ≤ V := le_sup_left.trans_eq f.symm
    have m := approximates_overlap p s u i k
    have n : Controlled A (U ⊔ (V ⊓ s.dom)) := by rw [← f]; exact z
    rw [f]
    exact approximates_union p l n m
  | shrink _ i j h => exact h.shrink i j
  | trans _ _ r s => exact r.trans s

open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts)
open Plurisubharmonic.Space

/-- The Runge property on every compact band of strictness, with
    simultaneous approximation at a finite set of new points. -/
theorem interval (l : Coordinates A) {c t : ℝ} (d : Continuous v₀)
    (e : Exhausts v₀) (s : CkStrictOn A 2 v₀ (v₀ ⁻¹' Icc c t)) (i : c ≤ t) :
    Approximates A (sublevel d c) (sublevel d t) :=
  passage_approximates p l (passage l d e s i)

end ANNS.ChapterIII.Bumping.Runge
