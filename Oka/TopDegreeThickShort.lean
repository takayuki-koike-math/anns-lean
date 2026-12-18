module

public import Oka.TopDegreeStabilization
public import Oka.TopDegreeThickLevels
public import Oka.PrincipalPartsUniform

/-! A single actual infinitesimal fibre detects a bound on the dimension of the entire higher image stalk. -/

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

open PrincipalParts

theorem short_on_fibre (n : ℕ) :
    Short ((image f q).obj M) y n ↔ thickDimension f M q y n ≤ n := by
  rw [thick_length h m b]
  exact short_iff (on_support f h m q)

theorem small_order {n : ℕ} (l : thickDimension f M q y n ≤ n) :
    Function.Bijective (thickBeta f M q y n) := by
  obtain ⟨t,d⟩ := (short_on_fibre h m b n).mpr l
  exact (thick_bijective h m b).mpr
    (DiscreteSupport.power_zero (on_support f h m q).1 t (d.trans (Nat.le_succ _)))

theorem positive_support :
    0 < localDim Y.A (moduleSupport ((image f q).obj M)) y ↔
      ∀ n, n < thickDimension f M q y n := by
  have e : (∃ n, Short ((image f q).obj M) y n) ↔
      localDim Y.A (moduleSupport ((image f q).obj M)) y ≤ 0 := by
    rw [← DiscreteSupport.finite_iff (on_support f h m q)]
    exact ⟨fun ⟨_,t⟩ => t.1,fun t => ⟨_,t,le_rfl⟩⟩
  rw [← not_le,← e,not_exists]
  simp only [short_on_fibre h m b,not_le]

omit b in
theorem positive_levels (t : Bound f M q) :
    AnalyticSubset Y.A {z | ∀ n, n < thickDimension f M q z n} :=
  thick_above h m t (fun n => n+1)

omit b in
theorem compact_test (t : Bound f M q) {K : Set Y} (c : IsCompact K) :
    ∃ (r : ℕ) (V : Opens Y), K ⊆ V ∧
      ∀ z ∈ V, localDim Y.A (moduleSupport ((image f q).obj M)) z ≤ 0 ↔
        thickDimension f M q z r ≤ r := by
  have a (z : Y) (n r : ℕ) (i : n ≤ r) (l : thickDimension f M q z n ≤ n) :
      thickDimension f M q z r ≤ r := by
    have s := (short_on_fibre h m (t z) n).mpr l
    exact (short_on_fibre h m (t z) r).mp ⟨s.1,s.2.trans i⟩
  obtain ⟨r,V,i,u⟩ := (thick_levels h m t).bound a c
  refine ⟨r,V,i,fun z hz => ?_⟩
  rw [← u z hz,← not_lt,positive_support h m (t z)]
  simp only [not_forall,not_lt]
end Oka.Grauert.AnalyticSpace.TopDegree
