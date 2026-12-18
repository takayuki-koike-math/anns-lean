module

public import Oka.FlatGermFinite

/-! Transport of generator equations across an isomorphism of local rings and a compatible additive equivalence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {n m : ℕ} {b : Fin n → R} {a : Fin m → Fin n → R}
variable {E : Type} [AddCommGroup E] [Module R E]

variable {S : Type} [CommRing S] {F : Type} [AddCommGroup F] [Module S F]

theorem Equational.transfer (r : Equational E b a) (φ : R ≃+* S) (ψ : E ≃+ F)
    (hs : ∀ z x, ψ (z • x) = φ z • ψ x) {v : Fin n → S} {w : Fin m → Fin n → S}
    (hv : ∀ i, φ (b i) = v i) (hw : ∀ j i, φ (a j i) = w j i) :
    Equational F v w := by
  intro x
  let u := ψ.symm ∘ x
  have h (i) : ψ (u i) = x i := ψ.apply_symm_apply _
  have e : ∑ i, v i • x i = ψ (∑ i, b i • u i) := by
    rw [map_sum]
    simp only [hs,hv,h]
  rw [e,map_eq_zero_iff ψ ψ.injective,r u]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨ψ ∘ y,fun i => ?_⟩
    rw [← h i,hy,map_sum]
    simp only [hs,hw,Function.comp_apply]
  · rintro ⟨y,hy⟩
    refine ⟨ψ.symm ∘ y,fun i => ψ.injective ?_⟩
    rw [h,hy,map_sum]
    simp only [hs,hw,Function.comp_apply,AddEquiv.apply_symm_apply]

theorem Equational.ring (r : Equational R b a) (φ : R ≃+* S)
    {v : Fin n → S} {w : Fin m → Fin n → S}
    (hv : ∀ i, φ (b i) = v i) (hw : ∀ j i, φ (a j i) = w j i) :
    Equational S v w :=
  r.transfer φ φ.toAddEquiv (fun z x => map_mul φ z x) hv hw
end Oka.Grauert.Perfect
