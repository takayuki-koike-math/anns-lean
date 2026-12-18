module

public import Oka.HilbertSamuelLowerDimension
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! A parameter ideal of minimal size in a local quotient, lifted to the ambient local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {A : Ideal R} {d n : ℕ}

open IsLocalRing
open scoped ENat

omit [IsNoetherianRing R] in
theorem minimal_radical (h : maximalIdeal R ∈ A.minimalPrimes) :
    maximalIdeal R ≤ A.radical := by
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun _ e => h.2 ⟨e.2,e.1⟩ (le_maximalIdeal e.2.ne_top)

theorem parameters_ring (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ∃ s : Finset R, (s.card : WithBot ℕ∞) = ringKrullDim R ∧
      Ideal.span (s : Set R) ≤ maximalIdeal R ∧
      ∃ n : ℕ, maximalIdeal R ^ n ≤ Ideal.span (s : Set R) := by
  obtain ⟨s,e,t⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  refine ⟨s,?_,e.1.2,Ideal.exists_pow_le_of_le_radical_of_fg
    (minimal_radical e) (IsNoetherian.noetherian _)⟩
  rw [← maximalIdeal_height_eq_ringKrullDim,← t]
  rfl

theorem parameters_modulo (a : A ≠ ⊤) :
    ∃ J : Ideal R, (J.spanFinrank : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ A) ∧
      J ≤ maximalIdeal R ∧ ∃ n : ℕ, maximalIdeal R ^ n ≤ J ⊔ A := by
  let _ := Ideal.Quotient.nontrivial_iff.mpr a
  let f := Ideal.Quotient.mk A
  have u : Function.Surjective f := Ideal.Quotient.mk_surjective
  let _ : IsLocalRing (R ⧸ A) := IsLocalRing.of_surjective' f u
  obtain ⟨s,t,b,n,l⟩ := parameters_ring (R ⧸ A)
  choose g e using (show Function.Surjective f from u)
  let J := Ideal.span (g '' (s : Set (R ⧸ A)))
  have m : Ideal.map f J = Ideal.span (s : Set (R ⧸ A)) := by
    unfold J
    rw [Ideal.map_span,Set.image_image]
    simp only [e,Set.image_id']
  refine ⟨J,?_,?_,n,?_⟩
  · have c := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (s.finite_toSet.image g)
    have k : J.spanFinrank ≤ s.card := by
      apply c.trans
      simpa using Set.ncard_image_le (s := (s : Set (R ⧸ A))) (f := g)
    rw [← t]
    exact Nat.cast_le.mpr k
  · have k : Ideal.map f J ≤ maximalIdeal (R ⧸ A) := m.le.trans b
    rw [← map_maximalIdeal_of_surjective f u] at k
    have v := Ideal.le_comap_map.trans (Ideal.comap_mono k)
    rw [Ideal.comap_map_of_surjective' f u,show RingHom.ker f = A from Ideal.mk_ker,
      sup_eq_left.mpr (le_maximalIdeal a)] at v
    exact v
  rw [← map_maximalIdeal_of_surjective f u,← Ideal.map_pow,← m] at l
  have v := Ideal.le_comap_map.trans (Ideal.comap_mono l)
  rwa [Ideal.comap_map_of_surjective' f u,show RingHom.ker f = A from Ideal.mk_ker] at v
end Oka.Grauert.HilbertSamuel
