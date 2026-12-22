module

public import ANNS.ChapterIII.GrauertContraction

/-! # ANNS III.2.188. Convexity of every positive sublevel of any normalized exhaustion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

open Oka.Stein Oka.Grauert.Leray
open ANNS.ChapterIII.Bumping ANNS.ChapterIII.Bumping.Support
open Exceptional Contraction Exhaustion Plurisubharmonic.Space
variable {v : R.space → ℝ} {a b c : ℝ} {q : ℕ}
variable (h : IsComplexSpace R) (m : IsComplexManifold R)
variable {Z : Set R.space} {V : Opens R.space} {f : R ⟶ T}
include h m

/-- A Runge open in a holomorphically convex manifold is
    holomorphically convex. We only use the compact hull bound. -/
theorem convex_open (s : HolomorphicallyConvex R)
    (q : ∀ K : Set R.space, IsCompact K → K ⊆ V → HolomorphicHull R K ⊆ V) :
    HolomorphicallyConvex (R.restrict V) := by
  intro L k
  let K := (Subtype.val : V → R.space) '' L
  have c : IsCompact K := k.image continuous_subtypeVal
  have i : K ⊆ V := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have d := Runge.compact_preimage (s K c) (q K c i)
  let X := ReducedFunctions.functions (open_complex h V)
    (Components.manifold_reduced (example_2_3_open m V))
  apply d.of_isClosed_subset (X.hull_closed L)
  intro x hx a r b
  let g := LocRingSpC.inclusion R V
  have u := hx (g.val.c.app (op ⊤) a) r
    (fun y hy => (congrArg norm (Contraction.pull_value g a y)).trans_le (b _ (mem_image_of_mem _ hy)))
  exact (congrArg norm (Contraction.pull_value g a x)).symm.trans_le u

theorem Tail.convex_level (t : Tail h v a) (i : a ≤ b) :
    HolomorphicallyConvex (R.restrict (sublevel t.continuous b)) := by
  have c : HolomorphicallyConvex R := Runge.convex_of_levels
    (A := ReducedFunctions.functions h (Components.manifold_reduced m))
    (c := a) t.continuous t.exhausts (fun _ e => t.approximate_reduced h m e)
  exact convex_open h m c fun _ k j => (t.approximate_reduced h m i).hull k j

theorem normalized_convex (t : Normalized h Z v) (i : 0 < b) :
    HolomorphicallyConvex (R.restrict (sublevel t.continuous b)) :=
  (tail_normalized h t i).convex_level h m le_rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

