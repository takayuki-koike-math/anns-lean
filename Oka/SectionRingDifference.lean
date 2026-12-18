module

public import Oka.SectionRingFunctor
public import Oka.AnalyticSpaceCotangentAffine
public import Oka.NullGlobal

/-! A global Hadamard lemma for any finite affine space over the complex numbers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

open Coordinates IsLocalRing

def centered (p : affine I) (i : I) : Obj (space I) :=
  coord i - (space I).scalars (p.val i)

theorem eval_centered (p q : affine I) (i : I) :
    eval (X := space I) q (centered p i) = q.val i - p.val i := by
  unfold centered
  rw [map_sub,eval_scalar]
  exact congrArg (· - p.val i) (axis_value q i)

theorem local_center (p : affine I) :
    Nullstellensatz.idealAt (S := (space I).R) (centered p) p =
      maximalIdeal ((space I).LocalRing p) := by
  rw [← axes_generate p]
  change Ideal.span (Set.range fun i => global (space I).R p (centered p i)) = _
  congr 2
  funext i
  exact map_sub (global (space I).R p) _ _

theorem difference (p : affine I) (s : Obj (space I)) :
    s - (space I).scalars (eval (X := space I) p s) ∈ Ideal.span (Set.range (centered p)) := by
  apply (Nullstellensatz.global_iff (space I).T (centered p) _ (euclidean_stein I)
    (space I).coherent).mpr
  intro q
  by_cases e : q = p
  · subst q
    rw [local_center]
    apply (maximal_iff (X := space I) p _).mpr
    change eval (X := space I) p _ = 0
    rw [map_sub,eval_scalar,sub_self]
  · obtain ⟨i,hi⟩ : ∃ i, q.val i ≠ p.val i := by
      by_contra! h
      exact e (Subtype.ext (funext h))
    have u : IsUnit (global (space I).R q (centered p i)) := by
      apply (StalkRing.unit_iff (space I).T (space I).atlas _).mpr
      change eval (X := space I) q (centered p i) ≠ 0
      rw [eval_centered]
      exact sub_ne_zero.mpr hi
    have k : global (space I).R q (centered p i) ∈
        Nullstellensatz.idealAt (S := (space I).R) (centered p) q :=
      Ideal.subset_span ⟨i,rfl⟩
    rw [Ideal.eq_top_of_isUnit_mem _ k u]
    exact Submodule.mem_top
end Oka.Grauert.AnalyticSpace.SectionRing
