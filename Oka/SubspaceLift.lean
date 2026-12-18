module

public import Oka.ComponentsColumns

/-! Relations of generators over a quotient ring are images of ambient relations. Correct the coefficients by a vector over the kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R T : Type} [CommRing R] [Ring T]
variable {X : Type} [AddCommGroup X] [Module R X] {I : Type}

theorem lift_relation (d : (I → R) →ₗ[R] X) (h : Function.Surjective d)
    (σ : R →+* T) (a : I → R) (k : d a ∈ RingHom.ker σ • (⊤ : Submodule R X)) :
    ∃ w : I → R, d w = 0 ∧ σ ∘ w = σ ∘ a := by
  have e : Submodule.map d (RingHom.ker σ • (⊤ : Submodule R (I → R))) =
      RingHom.ker σ • (⊤ : Submodule R X) := by
    rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr h]
  rw [← e] at k
  obtain ⟨v,hv,l⟩ := k
  refine ⟨a-v,by rw [map_sub,l,sub_self],funext fun i => ?_⟩
  have z : σ (v i) = 0 := JetLength.coefficients (RingHom.ker σ) hv i
  simp only [Function.comp_apply,Pi.sub_apply,map_sub,z,sub_zero]
end Oka.Grauert.Restriction


