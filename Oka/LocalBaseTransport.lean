module

public import Oka.LocalBaseParameters
public import Mathlib.RingTheory.Flat.Stability

/-! Flatness is invariant under simultaneous transport of scalars and vectors. No finiteness over the smaller ring is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {R S M N : Type} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module S N]

theorem flat_transfer (φ : R ≃+* S) (e : M ≃+ N)
    (h : ∀ t v, e (t • v) = φ t • e v) (f : Module.Flat S N) :
    Module.Flat R M := by
  let _ := φ.toRingHom.toAlgebra
  let _ := Module.compHom N φ.toRingHom
  let _ := IsScalarTower.of_compHom R S N
  let i : R ≃ₗ[R] S := LinearEquiv.ofBijective (Algebra.linearMap R S) φ.bijective
  let j : M ≃ₗ[R] N := { e with map_smul' := h }
  have : Module.Flat R S := Module.Flat.of_linearEquiv i.symm
  have := Module.Flat.trans R S N
  exact Module.Flat.of_linearEquiv j

theorem flat_congr (φ : R ≃+* S) (e : M ≃+ N)
    (h : ∀ t v, e (t • v) = φ t • e v) :
    Module.Flat R M ↔ Module.Flat S N := by
  refine ⟨flat_transfer φ.symm e.symm ?_,flat_transfer φ e h⟩
  intro t v
  apply e.injective
  rw [e.apply_symm_apply,h,e.apply_symm_apply,φ.apply_symm_apply]
end Oka.Grauert.LocalBase
