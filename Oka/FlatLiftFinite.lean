module

public import Oka.FlatLiftCoordinates

/-! A flat map of adic rings with finite layers factors every finite-level restriction through free modules at arbitrarily deep old orders. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open FibreTensor
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable {F Q : Type} [AddCommGroup F] [AddCommGroup Q] [Module R F] [Module R Q]
variable (φ : R →+* S) (I : Ideal R) (J L : Ideal S)
open scoped TensorProduct

variable (K) [Algebra K R] [IsNoetherianRing S]

include K in
theorem finite_stage (n : ℕ) (h : ∀ x ∈ I, φ x ∈ J ^ n)
    (e : Module.Finite K (R ⧸ I))
    (p : Module.Finite R (BaseTensor.res φ (S ⧸ J ^ n)))
    (w : Module.Flat R (BaseTensor.res φ S)) :
    ∃ m ≥ n, Nonempty (Factorization φ I (J ^ n) (J ^ m)) := by
  let _ := φ.toAlgebra
  let _ := Algebra.compHom S (algebraMap K R)
  let _ : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ := Module.compHom (BaseTensor.res φ (S ⧸ J ^ n)) (algebraMap K R)
  let _ : IsScalarTower K R (BaseTensor.res φ (S ⧸ J ^ n)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : Module.Flat R S := w
  let t := kills φ I (J ^ n) h
  obtain ⟨k,v,hv⟩ := FibreTensor.finite_presentation I t
  obtain ⟨m,hm,a,b,c⟩ := lift K (R := R) (S := S) J (project φ (J ^ n)) (combine I t v) hv n
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  exact ⟨m,hm,factor_of_lift φ I (J ^ n) (J ^ m) t v a b c⟩

include K in
theorem factors (h : ∀ x ∈ I, φ x ∈ J)
    (e : ∀ n : ℕ, Module.Finite K (R ⧸ I ^ n))
    (p : ∀ n : ℕ, Module.Finite R (BaseTensor.res φ (S ⧸ J ^ n)))
    (w : Module.Flat R (BaseTensor.res φ S)) : Factors φ I J := by
  intro n a l
  refine finite_stage K φ (I ^ a) J n ?_ (e a) (p n) w
  have t : Ideal.map φ I ≤ J := Ideal.map_le_iff_le_comap.mpr (fun _ hx => h _ hx)
  have j : Ideal.map φ (I ^ a) ≤ J ^ n := by
    rw [Ideal.map_pow]
    exact (Ideal.pow_right_mono t a).trans (Ideal.pow_le_pow_right l)
  exact Ideal.map_le_iff_le_comap.mp j
end Oka.Grauert.FlatLift
