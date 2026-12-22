module

public import ANNS.ChapterIII.PerezQuadraticDisc

/-! # ANNS III.3.18. Quadratic discs and their Hausdorff limit. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

/-- Keep the parametrizations of the approximating compacta as well as
the external rotation witnesses. The perturbation changes all coefficients. -/
theorem disc_sequence_of_comparison265 (cmp : Comparison265)
    (a : Admissible f U) (d : deriv f 0 = multiplier θ) :
    ∃ (β : ℕ → ℝ) (φ : ℕ → ℂ → ℂ) (R : ℕ → ℝ) (A : ℕ → NonemptyCompacts ℂ),
      Tendsto β atTop (𝓝 θ) ∧
      ∀ i, QuadraticDisc (rotated f θ (β i)) (β i) U (φ i) (R i) (A i) := by
  obtain ⟨α,hq,ht⟩ := quadratic_angles θ
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_rotations ht).eventually (perturb_admissible a))
  let β (i : ℕ) := α (i+N)
  have hb (i : ℕ) : Admissible (rotated f θ (β i)) U :=
    hN (i+N) (Nat.le_add_left _ _) _
  have hd (i : ℕ) : deriv (rotated f θ (β i)) 0 = multiplier (β i) := by
    rw [rotated,perturb_deriv a,d,multiplier_sub]
  choose φ R K w using fun i => quadratic_disc_of_comparison265 cmp (hb i) (hq (i+N)) (hd i)
  let A (i : ℕ) : NonemptyCompacts ℂ :=
    ⟨⟨K i,(w i).compactum.compact⟩,⟨0,(w i).compactum.zero⟩⟩
  exact ⟨β,φ,R,A,ht.comp (tendsto_add_atTop_nat N),w⟩

/-- The same strictly increasing subsequence is used for all the data.
L denotes the raw Hausdorff limit, and the final compactum is its filling. -/
theorem disc_subsequence (a : Admissible f U) {β : ℕ → ℝ} {ψ : ℕ → ℂ → ℂ}
    {S : ℕ → ℝ} {A : ℕ → NonemptyCompacts ℂ} (t : Tendsto β atTop (𝓝 θ))
    (w : ∀ i, QuadraticDisc (rotated f θ (β i)) (β i) U (ψ i) (S i) (A i)) :
    ∃ (L : NonemptyCompacts ℂ) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (A ∘ σ) atTop (𝓝 L) ∧ SiegelCompactum f (fill L) ∧
      fill L ⊆ closure U ∧ (fill L ∩ frontier U).Nonempty := by
  have hF (i : ℕ) : ContinuousOn (fun z => multiplier (β i - θ) * f z) (closure U) :=
    continuousOn_const.mul (f.continuousOn.mono a.branches.source)
  exact compactum_subsequence a hF (perturb_uniform a (tendsto_rotations t)) A
    (fun i => (w i).contained) (fun i => (w i).compactum.zero)
    (fun i => (w i).compactum.connected) (fun i => (w i).hits)
    (fun i => (w i).compactum.invariant)

/-- III.3.18 with the data needed in (266), after reindexing. -/
theorem disc_limit_of_comparison265 (cmp : Comparison265)
    (a : Admissible f U) (d : deriv f 0 = multiplier θ) :
    ∃ (β : ℕ → ℝ) (φ : ℕ → ℂ → ℂ) (R : ℕ → ℝ) (A : ℕ → NonemptyCompacts ℂ)
      (L : NonemptyCompacts ℂ), Tendsto β atTop (𝓝 θ) ∧
      (∀ i, QuadraticDisc (rotated f θ (β i)) (β i) U (φ i) (R i) (A i)) ∧
      Tendsto A atTop (𝓝 L) ∧ SiegelCompactum f (fill L) ∧
      fill L ⊆ closure U ∧ (fill L ∩ frontier U).Nonempty := by
  obtain ⟨β,φ,R,A,t,w⟩ := disc_sequence_of_comparison265 cmp a d
  obtain ⟨L,σ,hσ,hl⟩ := disc_subsequence a t w
  exact ⟨β ∘ σ,φ ∘ σ,R ∘ σ,A ∘ σ,L,t.comp hσ.tendsto_atTop,fun i => w (σ i),hl⟩

/-- The existence assertion (262) at every real angle, including rational angles.
This applies the v0.83.0 reduction with the quadratic case proved above. -/
theorem theorem_3_18_of_comparison265 (cmp : Comparison265)
    (a : Admissible f U) (d : deriv f 0 = multiplier θ) :
    ∃ K, SiegelCompactum f K ∧ (0 : ℂ) ∈ K ∧ K ⊆ closure U ∧
      (K ∩ frontier U).Nonempty ∧ f '' K = K ∧ f.symm '' K = K :=
  theorem_3_18_of_quadratic a d (quadratic_contact_of_comparison265 cmp U)

end ANNS.ChapterIII.Dynamics.Perez
