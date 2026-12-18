module

public import Oka.ForsterGermSquare
public import Oka.ForsterJetVector

/-! A bounded coefficient with zero first jet pulls back into the square of the maximal ideal at every corresponding source point. -/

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

namespace Patch

theorem to_square (P : Patch U V) (p : U) (b : B V)
    (h : ∀ j : Option I, First.eval j b (loc (P.image p)) = 0) :
    P.atPoint p b ∈ IsLocalRing.maximalIdeal (X.LocalRing p.val) ^ 2 := by
  let z := P.f.base p
  let m := IsLocalRing.maximalIdeal ((Coordinates.space I).LocalRing z)
  let n := IsLocalRing.maximalIdeal (X.LocalRing p.val)
  have a : Ideal.map (P.stalk p) m ≤ n := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    exact (maximal_iff p.val _).mpr ((P.value p _).trans ((maximal_iff z _).mp hs))
  have r : AnalyticGerm.Rep (O I) (StalkRing.germ (O I).R (P.into p) (bounded V b))
      (fun w => b.function w.val) :=
    ⟨V,P.into p,bounded V b,rfl,fun y => (bounded_loc b y).trans
      (b.function_apply (loc y)).symm⟩
  have e := First.germ_square (p := z) (b.analytic _ (P.into p)) r
    (h none) (fun i => h (some i))
  rw [P.at_eq]
  have l : Ideal.map (P.stalk p) (m ^ 2) ≤ n ^ 2 := by
    rw [Ideal.map_pow,pow_two,pow_two]
    exact Ideal.mul_mono a a
  exact l (Ideal.mem_map_of_mem _ e)

end Patch
end Oka.Grauert.Forster
