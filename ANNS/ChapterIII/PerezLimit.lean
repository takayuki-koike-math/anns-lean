module

public import ANNS.ChapterIII.PerezFilledImage
public import Mathlib.Topology.Sequences

/-! # ANNS III.3.18. Passage from approximating compacta to the desired compactum -/

@[expose] public section
noncomputable section

open Set Function Filter Metric TopologicalSpace
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {U : Set ℂ} {f : OpenPartialHomeomorph ℂ ℂ}

/-- The Hausdorff limit need not be full. The filling is performed after
taking this limit. Invariance for the chosen inverse follows from the forward
image equality. -/
theorem limit_compactum (hu : Admissible f U)
    {A : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ} {F : ℕ → ℂ → ℂ}
    (ha : Tendsto A atTop (𝓝 L)) (hs : ∀ i, (A i : Set ℂ) ⊆ closure U)
    (hz : ∀ i, (0 : ℂ) ∈ A i) (hc : ∀ i, IsConnected (A i : Set ℂ))
    (ht : ∀ i, ((A i : Set ℂ) ∩ frontier U).Nonempty)
    (hF : ∀ i, ContinuousOn (F i) (closure U))
    (hf : TendstoUniformlyOn F f atTop (closure U))
    (hi : ∀ i, F i '' (A i : Set ℂ) = (A i : Set ℂ)) :
    SiegelCompactum f (fill L) ∧ fill L ⊆ closure U ∧ (fill L ∩ frontier U).Nonempty := by
  obtain ⟨hL,h0,⟨z,hzL,hzU⟩⟩ := limit_contact ha hs hz ht
  have hK := ANNS.ChapterI.mini_exercise_3_7_iii ha hc
  have hb := hu.branches
  have hl := limit_invariant ha hu.bounded.isCompact_closure hL hs
    (f.continuousOn.mono hb.source) hF hf hi
  have hj : f.symm '' (L : Set ℂ) = (L : Set ℂ) := by
    calc
      _ = f.symm '' (f '' (L : Set ℂ)) := by rw [hl]
      _ = _ := by
        rw [image_image]
        exact (image_congr (fun _ hx => f.left_inv (hb.source (hL hx)))).trans (image_id _)
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := lemma_3_19_fill hu L.isCompact hK hL hl hj
  have hne : z ≠ 0 := by
    rw [hu.isOpen.frontier_eq] at hzU
    exact fun e => hzU.2 (e.symm ▸ hu.zero)
  have h6 : Branches f (fill L) :=
    ⟨hb.fixed,h4.trans hb.source,h4.trans hb.target,hb.regular.mono h4,hb.inverse.mono h4⟩
  exact ⟨⟨h1,h2,h3,subset_fill h0,⟨z,subset_fill hzL,0,subset_fill h0,hne⟩,h6,h5⟩,
    h4,z,subset_fill hzL,hzU⟩

/-- A convergent family of perturbations with invariant compacta touching
the boundary suffices. The subsequence and raw limit are retained. -/
theorem compactum_subsequence (hu : Admissible f U)
    {F : ℕ → ℂ → ℂ} (hF : ∀ i, ContinuousOn (F i) (closure U))
    (hf : TendstoUniformlyOn F f atTop (closure U))
    (A : ℕ → NonemptyCompacts ℂ) (hs : ∀ i, (A i : Set ℂ) ⊆ closure U)
    (hz : ∀ i, (0 : ℂ) ∈ A i) (hc : ∀ i, IsConnected (A i : Set ℂ))
    (ht : ∀ i, ((A i : Set ℂ) ∩ frontier U).Nonempty)
    (hi : ∀ i, F i '' (A i : Set ℂ) = (A i : Set ℂ)) :
    ∃ (L : NonemptyCompacts ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (A ∘ φ) atTop (𝓝 L) ∧ SiegelCompactum f (fill L) ∧
      fill L ⊆ closure U ∧ (fill L ∩ frontier U).Nonempty := by
  have hQ := NonemptyCompacts.isCompact_subsets_of_isCompact hu.bounded.isCompact_closure
  obtain ⟨L,_,φ,hφ,hl⟩ := hQ.tendsto_subseq (x := A) hs
  have ht' : TendstoUniformlyOn (F ∘ φ) f atTop (closure U) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hf ε hε)
  exact ⟨L,φ,hφ,hl,limit_compactum hu hl (fun i => hs (φ i)) (fun i => hz (φ i))
    (fun i => hc (φ i)) (fun i => ht (φ i)) (fun i => hF (φ i)) ht' (fun i => hi (φ i))⟩

end ANNS.ChapterIII.Dynamics.Perez
