module

public import Oka.AnalyticGermLocalVariation
public import Oka.NormalizeMap

/-! Coordinate differences generate the differences of every holomorphic germ on a parametrized target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan
variable {X : Type} [TopologicalSpace X] {A : Functions X} {x : X}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {I : Type} [Fintype I]

theorem add_differences [DecidableEq I] (u v : I → ℂ) :
    u + ∑ i, (v i - u i) • (Pi.single i (1 : ℂ) : I → ℂ) = v := by
  funext j
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  abel

theorem difference_mem (a : Atlas A) {u v : X → I → ℂ}
    (hu : VectorHol A x u) (t : v x = u x) {f : (I → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f (u x))
    {r : I → baseStalk A x} {s : baseStalk A x}
    (hd : ∀ i, Rep A (r i) (fun z => v z i - u z i))
    (hs : Rep A s (fun z => f (v z) - f (u z))) :
    s ∈ Ideal.span (range r) := by
  refine variation_mem a (fun i => Pi.single i (1 : ℂ)) hu hf hd
    (fun i => by rw [t,sub_self]) (hs.congr ?_)
  exact Eventually.of_forall fun y =>
    congrArg (fun l => f l - f (u y)) (add_differences (u y) (v y)).symm

theorem pull_vector {j : TopCat.of X ⟶ TopCat.of Y} (v : Map A B j)
    {u : Y → W} (h : VectorHol B (j x) u) : VectorHol A x (u ∘ j) :=
  fun l => pull_hol v (h l)
end Oka.Grauert.AnalyticGerm
