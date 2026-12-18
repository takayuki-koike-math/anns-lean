module

public import Oka.TopDegreeThickQuotient
public import Oka.FlatLengthCriterion

/-! Growth on the actual thickened fibres detects local freeness on arbitrary nonreduced bases. -/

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

theorem thick_bound (n : ℕ) :
    thickDimension f M q y n ≤
      Cohomology.dimension f M q y * LocalRank.ringLength Y.T Y.scalars y (n+1) := by
  rw [thick_length h m b,rank h m b]
  exact LocalRank.length_bound Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant)
    (on_support f h m q).1 _

theorem free_growth
    (l : LocalRank.FreeNear ((image f q).obj M) y (Cohomology.dimension f M q y)) (n : ℕ) :
    thickDimension f M q y n =
      Cohomology.dimension f M q y * LocalRank.ringLength Y.T Y.scalars y (n+1) := by
  rw [thick_length h m b]
  exact LocalRank.length_eq Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant) l _

theorem cofinal_growth :
    LocalRank.FreeNear ((image f q).obj M) y (Cohomology.dimension f M q y) ↔
      ∀ k, ∃ n ≥ k, thickDimension f M q y n =
        Cohomology.dimension f M q y * LocalRank.ringLength Y.T Y.scalars y (n+1) := by
  refine ⟨fun l k => ⟨k,le_rfl,free_growth h m b l k⟩,fun a => ?_⟩
  rw [rank h m b,LocalRank.free_iff_length Y.T Y.scalars _ y Y.atlas
    (RingHom.ext Y.reduce_constant) (on_support f h m q)]
  intro k
  obtain ⟨n,r,t⟩ := a k
  rw [thick_length h m b,rank h m b] at t
  exact ⟨n+1,r.trans (Nat.le_succ n),t⟩

theorem flat_growth :
    LocalRank.FlatAt Y.T Y.scalars ((image f q).obj M) y ↔
      ∀ n, thickDimension f M q y n =
        Cohomology.dimension f M q y * LocalRank.ringLength Y.T Y.scalars y (n+1) := by
  rw [LocalRank.flat_size Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant)
    (on_support f h m q),← rank h m b]
  exact ⟨free_growth h m b,fun a =>
    (cofinal_growth h m b).mpr fun k => ⟨k,le_rfl,a k⟩⟩
end Oka.Grauert.AnalyticSpace.TopDegree
