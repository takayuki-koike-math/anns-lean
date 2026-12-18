module

public import Oka.ForsterRestriction

/-! Every infinitesimal order of a bounded lift varies continuously, also for nonreduced spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace AnalyticSpace.Coordinates SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {V W : Opens (Coordinates.space I)} {U : Opens X}

open scoped Cut.Charts
namespace Patch

theorem control (P : Patch U V) (x : U) (k : ℕ) {b : ℕ → B V}
    (hb : Tendsto b atTop (𝓝 0)) :
    Cut.Approx (X.scalarAt x.val) (IsLocalRing.maximalIdeal (X.LocalRing x.val) ^ k)
      (fun n => P.atPoint x (b n)) := by
  let _ : LocallyCompactSpace (affine I) := isClosed_univ.locallyCompactSpace
  let _ := (Cut.scalar_context (euclidean_atlas I)).some
  have ht := ((bounded_cont V).tendsto _).comp hb
  rw [map_zero] at ht
  simp only [P.at_eq]
  refine stalk_jets (euclidean_atlas I) (euclidean_stein I) (P.into x) (P.stalk x)
    (P.scalar x) ?_ k _ ht
  intro W h s hs
  rw [maximal_iff]
  refine (P.value x _).trans ?_
  exact (StalkRing.eval_germ (Coordinates.space I).T h s).trans hs

end Patch
end Oka.Grauert.Forster
