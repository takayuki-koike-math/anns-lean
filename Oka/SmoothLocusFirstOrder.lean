module

public import Oka.SmoothLocusAlgebra
public import Oka.AnalyticJetLength

/-! The length of a first jet via the cotangent exact sequence over the ground field. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SmoothLocus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Module
open scoped ENat
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem first_order (I : Ideal R) [I.IsMaximal]
    (u : Module.finrank ℂ (R ⧸ I) = 1) [FiniteDimensional ℂ (R ⧸ I ^ 2)] :
    Module.finrank ℂ (R ⧸ I ^ 2) = 1 + Module.finrank (R ⧸ I) I.Cotangent := by
  let _ := Ideal.Quotient.field I
  let v := Ideal.pow_le_self (n := 2) (by decide : 2 ≠ 0) (I := I)
  let a := I.cotangentToQuotientSquare.restrictScalars ℂ
  let b := (Ideal.Quotient.factorₐ ℂ v).toLinearMap
  have s : Function.Surjective b := Ideal.Quotient.factor_surjective v
  have t : Function.Injective a := I.cotangentToQuotientSquare_injective
  have e : LinearMap.ker b = LinearMap.range a := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
      intro hx
      have m : x ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hx
      exact ⟨I.toCotangent ⟨x,m⟩, I.toCotangent_to_quotient_square ⟨x,m⟩⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨w,rfl⟩ := I.toCotangent_surjective y
      change b (I.cotangentToQuotientSquare (I.toCotangent w)) = 0
      rw [I.toCotangent_to_quotient_square]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr w.property
  let _ : IsScalarTower ℂ (R ⧸ I) I.Cotangent := by
    constructor
    intro c y z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
    change (c • r) • z = c • (r • z)
    exact smul_assoc c r z
  rw [← b.finrank_range_add_finrank_ker,LinearMap.range_eq_top.mpr s,
    finrank_top,u,e,LinearMap.finrank_range_of_inj t,
    ← Module.finrank_mul_finrank ℂ (R ⧸ I) I.Cotangent,u,one_mul]
end Oka.Grauert.AnalyticSpace.SmoothLocus
