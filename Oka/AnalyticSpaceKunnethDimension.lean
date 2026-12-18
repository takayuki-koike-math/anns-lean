module

public import Oka.AnalyticSpaceKunnethCohomology
public import Oka.AnalyticSpaceCohomologyNumbers

/-! Finite dimensionality and convolution of cohomology dimensions on products when both supports are compact. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule BaseChange LeraySplitting Cohomology


namespace Kunneth
variable {W X Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} (sq : IsProduct j g)
variable {M : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} Z.R}
variable (h : IsCompact (moduleSupport M)) (m : Coherent X.R M) (n : Coherent Z.R N)
variable (l : IsCompact (moduleSupport N))

open TensorProduct
include sq h m n l

theorem finite (r : ℕ) : FiniteDimensional ℂ ↥(H W (exterior j g M N) r) := by
  let _ : ∀ q, FiniteDimensional ℂ ↥(H X M q) := finite_support h m
  let _ : ∀ q, FiniteDimensional ℂ ↥(H Z N q) := finite_support l n
  let e := cohomology sq h m n r
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

theorem dimension (r : ℕ) :
    number W (exterior j g M N) r =
      ∑ i ∈ Finset.range (r+1), number X M i * number Z N (r-i) := by
  let _ : ∀ q, FiniteDimensional ℂ ↥(H X M q) := finite_support h m
  let _ : ∀ q, FiniteDimensional ℂ ↥(H Z N q) := finite_support l n
  unfold number
  rw [(cohomology sq h m n r).finrank_eq,Module.finrank_pi_fintype,Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Module.finrank_tensorProduct

theorem antidiagonal (r : ℕ) :
    number W (exterior j g M N) r =
      ∑ v ∈ Finset.antidiagonal r, number X M v.1 * number Z N v.2 :=
  (dimension sq h m n l r).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => number X M i * number Z N k) r).symm
end Kunneth
end Oka.Grauert.AnalyticSpace
