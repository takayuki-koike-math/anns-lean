module

public import ANNS.ChapterIII.PerezLimit
public import ANNS.ChapterIII.PerezPerturbation
public import ANNS.ChapterIII.PerezQuadratic

/-! # ANNS III.3.18. Reduction to the quadratic irrational case of III.3.24

The only remaining mathematical input here is the boundary contact construction
for quadratic irrational multipliers. It is explicitly quantified. The proof retains
the sequence, its subsequence and the raw limit for external rotation numbers.
-/

@[expose] public section
noncomputable section

open Set Function Filter Metric TopologicalSpace
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {U : Set ℂ} {f : OpenPartialHomeomorph ℂ ℂ} {θ : ℝ}

/-- The output needed from III.3.24, not assumed for arbitrary angles. -/
def QuadraticContact (U : Set ℂ) : Prop :=
  ∀ (g : OpenPartialHomeomorph ℂ ℂ) (α : ℝ), Admissible g U →
    RealQuadratic α → deriv g 0 = multiplier α →
    ∃ K, SiegelCompactum g K ∧ K ⊆ closure U ∧ (K ∩ frontier U).Nonempty

def rotated (f : OpenPartialHomeomorph ℂ ℂ) (θ β : ℝ) :=
  perturb f (multiplier (β - θ)) (multiplier_ne_zero _)

/-- The explicit quadratic approximating family, discarding only an initial segment. -/
theorem approximants (hu : Admissible f U) (hm : deriv f 0 = multiplier θ)
    (h24 : QuadraticContact U) :
    ∃ (β : ℕ → ℝ) (A : ℕ → NonemptyCompacts ℂ),
      Tendsto β atTop (𝓝 θ) ∧
      ∀ i, RealQuadratic (β i) ∧ Admissible (rotated f θ (β i)) U ∧
        deriv (rotated f θ (β i)) 0 = multiplier (β i) ∧
        SiegelCompactum (rotated f θ (β i)) (A i) ∧
        (A i : Set ℂ) ⊆ closure U ∧ ((A i : Set ℂ) ∩ frontier U).Nonempty := by
  obtain ⟨a,ha,ht⟩ := quadratic_angles θ
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_rotations ht).eventually (perturb_admissible hu))
  let β (i : ℕ) := a (i+N)
  have hb (i : ℕ) : Admissible (rotated f θ (β i)) U :=
    hN (i+N) (Nat.le_add_left _ _) _
  have hd (i : ℕ) : deriv (rotated f θ (β i)) 0 = multiplier (β i) := by
    rw [rotated,perturb_deriv hu,hm,multiplier_sub]
  choose K hK using fun i => h24 _ _ (hb i) (ha (i+N)) (hd i)
  let A (i : ℕ) : NonemptyCompacts ℂ := ⟨⟨K i,(hK i).1.compact⟩,(hK i).1.connected.nonempty⟩
  exact ⟨β,A,ht.comp (tendsto_add_atTop_nat N),
    fun i => ⟨ha (i+N),hb i,hd i,hK i⟩⟩

theorem limit_of_quadratic_approximation (hu : Admissible f U)
    (hm : deriv f 0 = multiplier θ) (h24 : QuadraticContact U) :
    ∃ (β : ℕ → ℝ) (A : ℕ → NonemptyCompacts ℂ) (L : NonemptyCompacts ℂ),
      Tendsto β atTop (𝓝 θ) ∧
      (∀ i, RealQuadratic (β i) ∧ Admissible (rotated f θ (β i)) U ∧
        deriv (rotated f θ (β i)) 0 = multiplier (β i) ∧
        SiegelCompactum (rotated f θ (β i)) (A i) ∧
        (A i : Set ℂ) ⊆ closure U ∧ ((A i : Set ℂ) ∩ frontier U).Nonempty) ∧
      Tendsto A atTop (𝓝 L) ∧ SiegelCompactum f (fill L) ∧
      fill L ⊆ closure U ∧ (fill L ∩ frontier U).Nonempty := by
  obtain ⟨β,A,ht,h⟩ := approximants hu hm h24
  have hF (i : ℕ) : ContinuousOn (fun z => multiplier (β i - θ) * f z) (closure U) :=
    continuousOn_const.mul (f.continuousOn.mono hu.branches.source)
  obtain ⟨L,φ,hφ,ha,hK⟩ := compactum_subsequence hu hF
    (perturb_uniform hu (tendsto_rotations ht)) A
    (fun i => (h i).2.2.2.2.1) (fun i => (h i).2.2.2.1.zero)
    (fun i => (h i).2.2.2.1.connected) (fun i => (h i).2.2.2.2.2)
    (fun i => (h i).2.2.2.1.invariant)
  exact ⟨β ∘ φ, A ∘ φ,L,ht.comp hφ.tendsto_atTop,fun i => h (φ i),ha,hK⟩

/-- All real angles, including rational angles, from the quadratic case. -/
theorem theorem_3_18_of_quadratic (hu : Admissible f U)
    (hm : deriv f 0 = multiplier θ) (h24 : QuadraticContact U) :
    ∃ K, SiegelCompactum f K ∧ (0 : ℂ) ∈ K ∧ K ⊆ closure U ∧
      (K ∩ frontier U).Nonempty ∧ f '' K = K ∧ f.symm '' K = K := by
  obtain ⟨_,_,L,_,_,_,hk,hs,hc⟩ := limit_of_quadratic_approximation hu hm h24
  exact ⟨fill L,hk,hk.zero,hs,hc,hk.invariant,hk.inverse_invariant⟩

end ANNS.ChapterIII.Dynamics.Perez