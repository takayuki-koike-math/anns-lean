module

public import Oka.FlatnessTensor
public import Mathlib.RingTheory.Length

/-! Induction on finite length by removing a simple submodule over a local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteLayer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R : Type} [CommRing R] {A B E : Type} [AddCommGroup A] [Module R A]
variable [AddCommGroup B] [Module R B] [AddCommGroup E] [Module R E]
open scoped TensorProduct

variable [IsLocalRing R]

theorem simple_submodule (h : IsFiniteLength R E) [Nontrivial E] :
    ∃ L : Submodule R E, L ≠ ⊥ ∧ Nonempty ((R ⧸ maximalIdeal R) ≃ₗ[R] L) := by
  obtain ⟨_,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  obtain ⟨L,hL⟩ := IsAtomic.exists_atom (Submodule R E)
  have s := isSimpleModule_iff_isAtom.mpr hL
  obtain ⟨J,hJ,e⟩ := (isSimpleModule_iff_quot_maximal (R := R) (M := L)).mp s
  rw [eq_maximalIdeal hJ] at e
  exact ⟨L,hL.1,⟨e.some.symm⟩⟩

theorem induction (P : ∀ (E : Type) [AddCommGroup E] [Module R E], Prop)
    (zero : ∀ (E : Type) [AddCommGroup E] [Module R E] [Subsingleton E], P E)
    (step : ∀ (E : Type) [AddCommGroup E] [Module R E] (L : Submodule R E),
      ((R ⧸ maximalIdeal R) ≃ₗ[R] L) → P (E ⧸ L) → P E)
    (h : IsFiniteLength R E) : P E := by
  generalize hr : Module.length R E = n
  induction n using WellFoundedLT.induction generalizing E with
  | ind n ih =>
    cases subsingleton_or_nontrivial E with
    | inl hs => exact zero E
    | inr ht =>
      obtain ⟨L,he,⟨e⟩⟩ := simple_submodule h
      obtain ⟨_,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
      apply step E L e
      exact ih _ (hr ▸ L.length_quotient_lt he) (h.of_surjective L.mkQ_surjective) rfl
end Oka.Grauert.FiniteLayer
