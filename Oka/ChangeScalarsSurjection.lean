module

public import Oka.ChangeScalarsTensor

/-! For surjective scalar maps the semilinear map is onto exactly when its extension of scalars is onto. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ChangeScalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)

theorem extend_onto (a : Function.Surjective v) :
    let _ := φ.toAlgebra
    Function.Surjective (extend v) := by
  let _ := φ.toAlgebra
  dsimp only
  intro y
  obtain ⟨x,rfl⟩ := a y
  exact ⟨_,on_unit v x⟩

theorem extend_onto_iff (e : Function.Surjective φ) :
    let _ := φ.toAlgebra
    Function.Surjective (extend v) ↔ Function.Surjective v := by
  let _ := φ.toAlgebra
  refine ⟨fun a y => ?_,extend_onto v⟩
  have t : QuotientTest φ (RingHom.ker φ) ⊥ := by
    constructor
    · intro s
      obtain ⟨r,rfl⟩ := e s
      exact ⟨r,by simp⟩
    intro r h
    exact RingHom.mem_ker.mpr h
  obtain ⟨x,hx⟩ := tensor_lift v t a y
  rw [Submodule.bot_smul,Submodule.mem_bot,sub_eq_zero] at hx
  exact ⟨x,hx⟩
end Oka.Grauert.ChangeScalars
