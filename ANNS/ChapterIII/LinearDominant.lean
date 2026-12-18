module

public import ANNS.ChapterIII.LinearElimination

/-! # ANNS III.2.43. Noether normalization of the germ by a surjective complex-linear projection -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

variable [FiniteDimensional ℂ V]

theorem reduce_linear {ρ : V →L[ℂ] Space (m+1)} (h : Small ρ Z a)
    (hs : Function.Surjective ρ) (hn : ¬ ∀ᶠ x in 𝓝 (0 : Space (m+1)), x ∈ ρ '' Z) :
    ∃ (τ : V →L[ℂ] Space m) (T : Set V), Function.Surjective τ ∧ Small τ T a ∧
      ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ T := by
  let L : (Space m × ℂ) ≃L[ℂ] Space (m+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Space,Module.finrank_prod])
  let u := L.symm.toContinuousLinearMap.comp ρ
  apply project_one (ρ := u) (h.rotate L) (L.symm.surjective.comp hs)
  intro hh
  apply hn
  filter_upwards [(linear_tendsto_zero L.symm).eventually hh] with x hx
  obtain ⟨z,hz,he⟩ := hx
  exact ⟨z,hz,L.symm.injective he⟩

theorem continue_linear {σ : V →L[ℂ] Space n} (h : Small σ Z a)
    (hs : Function.Surjective σ) :
    ∃ (m : ℕ) (τ : V →L[ℂ] Space m) (T : Set V), Function.Surjective τ ∧
      Dominant τ T a ∧ ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ T := by
  induction n generalizing Z with
  | zero =>
    refine ⟨0,σ,Z,hs,⟨h,Eventually.of_forall ?_⟩,Eventually.of_forall fun _ ↦ Iff.rfl⟩
    exact fun _ ↦ ⟨a,h.point,Subsingleton.elim _ _⟩
  | succ n ih =>
    by_cases hf : ∀ᶠ x in 𝓝 (0 : Space (n+1)), x ∈ σ '' Z
    · exact ⟨_,σ,Z,hs,⟨h,hf⟩,Eventually.of_forall fun _ ↦ Iff.rfl⟩
    obtain ⟨τ,T,ht,hτ,he⟩ := reduce_linear h hs hf
    obtain ⟨m,u,U,hu,hd,he'⟩ := ih hτ ht
    exact ⟨m,u,U,hu,hd,(he.and he').mono fun _ hx ↦ hx.1.trans hx.2⟩

theorem linear_dominant {A : Set (Space n)} (hA : AnalyticSetAt A 0) (ha : 0 ∈ A) :
    ∃ (m : ℕ) (π : Space n →L[ℂ] Space m) (T : Set (Space n)), Function.Surjective π ∧
      Dominant π T 0 ∧ ∀ᶠ z in 𝓝 0, z ∈ A ↔ z ∈ T := by
  have hs : Small (fun z : Space n ↦ z) A 0 := by
    simpa only [sub_zero, id] using small_start hA ha
  exact continue_linear (σ := ContinuousLinearMap.id ℂ _) hs Function.surjective_id

end ANNS.ChapterIII.Parametrization
