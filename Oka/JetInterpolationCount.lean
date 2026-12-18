module

public import Oka.JetInterpolationTest

/-! The codimension imposed by finitely many fibre tests is the sum of their individual codimensions, at every order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts FormalComparison
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hc : (D.map ⊤).comp c = b.scalars)

theorem count_of_onto {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (l : V →ₗ[ℂ] W) (e : Function.Surjective l)
    (K : Submodule ℂ V) (he : l.ker = K) :
    Tests.count K = Module.finrank ℂ W := by
  rw [← he]
  exact (LinearMap.quotKerEquivOfSurjective _ e).finrank_eq

include a b H hk hN
theorem count_local (F : Finset Y) (n : ℕ) :
    globalCount u w q c a b F n =
      Module.finrank ℂ (localConditions u w q c a b (F : Set Y) (fun _ => n)) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  have he := F.finite_toSet
  have t := test_surjective u w q c a b H hk hN (Leray.isolated_of he.isClosed he.isDiscrete)
    (fun _ => n)
  exact count_of_onto (test u w q c a b (F : Set Y) (fun _ => n)) t
    (globalKernel u w q c a b (F,n)) (test_ker u w q c a b F n)

include hc
omit H [SecondCountableTopology Y] in
theorem class_finite (p : Y) (n : ℕ) :
    FiniteDimensional ℂ (pointClass u w q c p a b n).range := by
  have h := point_finite u w q c p a b hk hN hc n
  rw [← count_ker] at h
  exact Module.Finite.of_surjective _ (pointClass u w q c p a b n).quotKerEquivRange.surjective

theorem count_sum (F : Finset Y) (n : ℕ) :
    globalCount u w q c a b F n = ∑ y ∈ F, pointCount u w q c y a b n := by
  rw [count_local u w q c a b H hk hN F n]
  have fin (y : (F : Set Y)) := class_finite u w q c a b hk hN hc y.val n
  unfold localConditions
  rw [Module.finrank_pi_fintype]
  rw [← F.sum_attach]
  apply Finset.sum_congr
  · exact Finset.ext fun y => by simp
  intro y _
  exact (class_rank u w q c y.val a b n).symm
end Oka.Grauert.JetInterpolation
