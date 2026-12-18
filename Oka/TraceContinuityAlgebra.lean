module

public import Oka.TraceLongNatural
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-! A linear map out of a completion to a module annihilated by a power factors through the corresponding jet. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceContinuity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A V W : Type} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
variable {I : Ideal A} {n : ℕ} (fg : I.FG) (h : I^n ≤ Module.annihilator A W)

include fg h

theorem depends (f : AdicCompletion I V →ₗ[A] W) :
    LinearMap.ker (AdicCompletion.eval I V n) ≤ LinearMap.ker f := by
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval fg,Submodule.smul_le]
  intro a ha x _
  rw [LinearMap.mem_ker,map_smul]
  exact Module.mem_annihilator.mp (h ha) _

theorem congr (f : AdicCompletion I V →ₗ[A] W) (x y : AdicCompletion I V)
    (e : AdicCompletion.eval I V n x = AdicCompletion.eval I V n y) : f x = f y := by
  have t := depends fg h f (show x-y ∈ LinearMap.ker (AdicCompletion.eval I V n) from
    LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self]))
  rwa [LinearMap.mem_ker,map_sub,sub_eq_zero] at t

theorem ext (f g : AdicCompletion I V →ₗ[A] W)
    (e : ∀ v, f (AdicCompletion.of I V v) = g (AdicCompletion.of I V v)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,hv⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I V n x)
  have t : AdicCompletion.eval I V n x = AdicCompletion.eval I V n (AdicCompletion.of I V v) :=
    hv.symm
  exact (congr fg h f _ _ t).trans ((e v).trans (congr fg h g _ _ t).symm)
end Oka.Grauert.TraceContinuity
