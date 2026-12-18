module

public import Oka.BaseTensorRestrict

/-! Restriction preserves finite length when the map on residue fields is onto. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {E E' M N : Type}
variable [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E']
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
open scoped TensorProduct

variable [IsLocalRing R] [IsLocalRing S]
variable (l : ∀ r ∈ maximalIdeal R, φ r ∈ maximalIdeal S)
variable (s : ∀ y : S, ∃ r, y - φ r ∈ maximalIdeal S)

include l s in
theorem residue_finite (t : (S ⧸ maximalIdeal S) ≃ₗ[S] E) :
    IsFiniteLength R (res φ E) := by
  let a := LinearMap.toSpanSingleton R (res φ E) (t 1)
  have e (r : R) : a r = (show res φ E from t (Ideal.Quotient.mk _ (φ r))) := by
    change φ r • t 1 = t (Ideal.Quotient.mk _ (φ r))
    rw [← map_smul]
    change t (Ideal.Quotient.mk _ (φ r) * 1) = _
    rw [mul_one]
  have k : maximalIdeal R ≤ a.ker := by
    intro r hr
    rw [LinearMap.mem_ker,e]
    change t (Ideal.Quotient.mk _ (φ r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (l r hr),map_zero]
  have h : Function.Surjective ((maximalIdeal R).liftQ a k) := by
    intro z
    obtain ⟨y,rfl⟩ := t.surjective z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r,hr⟩ := s y
    exact ⟨Submodule.Quotient.mk r,(e r).trans
      (congrArg t (Ideal.Quotient.eq.mpr hr).symm)⟩
  have fl : IsFiniteLength R (R ⧸ maximalIdeal R) := by
    have : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R,inferInstance,⟨LinearEquiv.refl _ _⟩⟩
    rw [← Module.length_ne_top_iff,Module.length_eq_one]
    exact ENat.natCast_ne_top 1
  exact fl.of_surjective h

include l s in
theorem finite (k : IsFiniteLength S E) : IsFiniteLength R (res φ E) := by
  refine FiniteLayer.induction (R := S)
    (fun Y _ _ => IsFiniteLength R (res φ Y)) ?_ ?_ k
  · intro Y _ _ h
    have : Subsingleton (res φ Y) := h
    exact .of_subsingleton
  · intro Y _ _ W e ih
    exact finite_extension φ W (residue_finite φ l s e) ih
end Oka.Grauert.BaseTensor
