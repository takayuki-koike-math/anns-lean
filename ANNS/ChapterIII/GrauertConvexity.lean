module

public import ANNS.ChapterIII.BumpConvexity

/-! # ANNS III.2.181. Holomorphic convexity and global Andreotti-Grauert finiteness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

open Oka.Stein Oka.Grauert.Leray
open ANNS.ChapterIII.Bumping ANNS.ChapterIII.Bumping.Support
open Contraction Exhaustion Plurisubharmonic.Space
variable {v : R.space → ℝ} {a b c : ℝ} {q : ℕ}
variable (h : IsComplexSpace R) (m : IsComplexManifold R)
include m

theorem Tail.approximate (t : Tail h v a) (j : a ≤ b) :
    Runge.Approximates (ThickModel.functions h) (sublevel t.continuous b) ⊤ := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  exact Runge.global_approximation (ThickModel.atlas h) (coordinates m)
    t.continuous t.exhausts (fun x p => t.strict x (j.trans p))

theorem Tail.approximate_reduced (t : Tail h v a) (j : a ≤ b) :
    Runge.Approximates (ReducedFunctions.functions h (Components.manifold_reduced m))
      (sublevel t.continuous b) ⊤ :=
  (t.approximate h m j).transfer (Potentials.same_reduced h (Components.manifold_reduced m))

theorem one_convex (s : StronglyOneConvex h) :
    OneConvex (ReducedFunctions.functions h (Components.manifold_reduced m)) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  obtain ⟨v,a,t⟩ := tail_of_convex h s
  exact Runge.one_of_levels (ReducedFunctions.atlas h (Components.manifold_reduced m))
    (c := a) t.continuous t.exhausts (fun _ i => t.approximate_reduced h m i)

/-- III.2.181. There is no longer an assumption on the finiteness
    of any cohomology group. -/
theorem convex (s : StronglyOneConvex h) : HolomorphicallyConvex R :=
  (one_convex h m s).1

/-- Full positive-degree finiteness on the given manifold. The
    coefficients are arbitrary coherent modules on the manifold. -/
theorem andreotti_grauert (s : StronglyOneConvex h) (q : ℕ) (hq : 0 < q) :
    FiniteDegree R q := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  have t := (positive_iff (ReducedFunctions.atlas h (Components.manifold_reduced m))).mpr
    (one_convex h m s)
  rw [OkaSpace.reduced_scalars h (Components.manifold_reduced m)] at t
  exact (finite_iff q).mpr (t q hq)

/-- The converse of III.2.157 on manifolds. -/
theorem stein_of_complete (s : StronglyOneComplete h) : SteinSpace R := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  obtain ⟨v,k,e,p⟩ := s
  have d : Continuous v := continuous_iff_continuousAt.mpr fun x => CkAt.cont (k x trivial)
  apply (stein_iff_oka h).mpr
  exact Runge.stein_of_levels (ThickModel.atlas h) d e
    (fun b => Tail.approximate h m (a := b) ⟨d,e,fun x _ => p x trivial⟩ le_rfl)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
