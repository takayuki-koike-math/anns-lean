module

public import Oka.JetRingFinite

/-! The maximal length test at arbitrarily high orders is equivalent to independence over a Noetherian local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetLength
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R V : Type} [CommRing R] [Module ℂ R] [IsScalarTower ℂ R R]
variable [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
variable {I : Type} [Fintype I] (J : Ideal R) (v : I → V)


variable [IsLocalRing R] [IsNoetherianRing R]
variable (h : Function.Surjective (Fintype.linearCombination R v))
variable (hf : ∀ n : ℕ, FiniteDimensional ℂ (scalars (J^n)))

include h hf

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem of_injective (hi : Function.Injective (Fintype.linearCombination R v)) (n : ℕ) :
    Module.finrank ℂ (pieces (J^n) V) = Fintype.card I * Module.finrank ℂ (scalars (J^n)) := by
  apply (equality_iff _ v h (hf n)).mpr
  intro a ha i
  rw [hi (ha.trans (map_zero _).symm),Pi.zero_apply]
  exact (J^n).zero_mem

theorem of_cofinal (hj : J ≠ ⊤) (he : ∀ k : ℕ, ∃ n ≥ k,
    Module.finrank ℂ (pieces (J^n) V) = Fintype.card I * Module.finrank ℂ (scalars (J^n))) :
    Function.Injective (Fintype.linearCombination R v) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  funext i
  apply (show a i ∈ (⊥ : Ideal R) → a i = 0 from id)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing J hj,Ideal.mem_iInf]
  intro k
  obtain ⟨n,hk,hn⟩ := he k
  exact Ideal.pow_le_pow_right hk ((equality_iff _ v h (hf n)).mp hn a ha i)

theorem strict (hj : J ≠ ⊤) (hi : ¬Function.Injective (Fintype.linearCombination R v)) :
    ∃ k : ℕ, ∀ n ≥ k, Module.finrank ℂ (pieces (J^n) V) <
      Fintype.card I * Module.finrank ℂ (scalars (J^n)) := by
  by_contra! hn
  apply hi (of_cofinal J v h hf hj ?_)
  intro k
  obtain ⟨n,hk,e⟩ := hn k
  exact ⟨n,hk,le_antisymm (bound _ v h (hf n)) e⟩

end Oka.Grauert.JetLength
