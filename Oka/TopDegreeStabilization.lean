module

public import Oka.TopDegreeThickQuotient
public import Oka.DiscreteSupportFinite

/-! Equality at consecutive orders detects the complete stalk and all later actual groups. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {y : Y}
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)
include h m b

open LocalRank
variable {n : ℕ}

theorem thick_bijective :
    Function.Bijective (thickBeta f M q y n) ↔
    powers Y.T Y.scalars ((image f q).obj M) y (n+1) = ⊥ := by
  rw [← thick_kernel h m b n,LinearMap.ker_eq_bot]
  exact ⟨fun a => a.1,fun j => ⟨j,(thick_data h m b n).1⟩⟩

omit h m b in
theorem stable_length (e : Function.Bijective (thickBeta f M q y n)) :
    thickDimension f M q y n = Module.finrank ℂ (G Y.scalars ((image f q).obj M) y) :=
  (LinearEquiv.ofBijective _ e).finrank_eq.symm

theorem stable_later (e : Function.Bijective (thickBeta f M q y n)) {k : ℕ} (l : n ≤ k) :
    Function.Bijective (thickBeta f M q y k) :=
  (thick_bijective h m b).mpr (le_bot_iff.mp
    ((DiscreteSupport.power_le _ _ (Nat.succ_le_succ l)).trans ((thick_bijective h m b).mp e).le))

theorem strict_growth (e : ¬ Function.Bijective (thickBeta f M q y n)) :
    thickDimension f M q y n < thickDimension f M q y (n+1) := by
  rw [thick_length h m b,thick_length h m b]
  exact DiscreteSupport.length_lt (on_support f h m q).1 (mt (thick_bijective h m b).mpr e)

theorem stable_iff :
    thickDimension f M q y n = thickDimension f M q y (n+1) ↔
      Function.Bijective (thickBeta f M q y n) := by
  refine ⟨fun l => Classical.byContradiction fun e => (strict_growth h m b e).ne l,fun v => ?_⟩
  exact (stable_length v).trans (stable_length (stable_later h m b v (Nat.le_succ n))).symm

theorem stabilized (e : localDim Y.A (moduleSupport ((image f q).obj M)) y ≤ 0)
    (l : Module.finrank ℂ (G Y.scalars ((image f q).obj M) y) ≤ n+1) :
    Function.Bijective (thickBeta f M q y n) :=
  (thick_bijective h m b).mpr (DiscreteSupport.power_zero (on_support f h m q).1
    ((DiscreteSupport.finite_iff (on_support f h m q)).mpr e) l)

theorem isolated_iff_stable :
    localDim Y.A (moduleSupport ((image f q).obj M)) y ≤ 0 ↔
      ∃ k, thickDimension f M q y k = thickDimension f M q y (k+1) := by
  refine ⟨fun a => ⟨_,(stable_iff h m b).mpr (stabilized h m b a (Nat.le_succ _))⟩,?_⟩
  rintro ⟨k,e⟩
  exact DiscreteSupport.zero_dimension (on_support f h m q)
    ((thick_bijective h m b).mp ((stable_iff h m b).mp e))
end Oka.Grauert.AnalyticSpace.TopDegree
