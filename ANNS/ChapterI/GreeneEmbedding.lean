module

public import ANNS.ChapterI.GreeneProper

/-! # ANNS I.8.66 — proper smooth embeddings from scalar compact approximation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable [FiniteDimensional ℝ E] {S : Set H}
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable [LocallyCompactSpace M] [SecondCountableTopology M]

/-- There is no injective immersion or escaping function in the assumptions.
The number of colours may be smaller than k, by repeating colours. -/
theorem embedding_of_blocks (hH : IsClosed (H : Set C(M,ℝ))) (h : Separates E H)
    (hk : 2*finrank ℝ E < k) (B : Fin k → Blocks H) (hc : Covers B) :
    ∃ f : Fin k → H,IsProperMap (realize f) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) ∞ (realize f) := by
  obtain ⟨S,hs,h₀,ht⟩ := compact_tests H
  obtain ⟨a,ha⟩ := proper_center B hc hH hs
  obtain ⟨p,hp,hi,hm⟩ := perturb hH h ht h₀ hk a
  have hpr := ha p hp
  exact ⟨a+p,hpr,hm,(IsClosedEmbedding.of_continuous_injective_isClosedMap hpr.continuous hi
    hpr.isClosedMap).isEmbedding⟩

theorem embedding_of_fewer_blocks {l : ℕ} (hl : 0 < l) (hle : l ≤ 2*finrank ℝ E+1)
    (hH : IsClosed (H : Set C(M,ℝ))) (h : Separates E H)
    (B : Fin l → Blocks H) (hc : Covers B) :
    ∃ f : Fin (2*finrank ℝ E+1) → H,IsProperMap (realize f) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,Fin (2*finrank ℝ E+1) → ℝ) ∞
        (realize f) := by
  let r : Fin (2*finrank ℝ E+1) → Fin l :=
    fun i ↦ if h' : i.val < l then ⟨i.val,h'⟩ else ⟨0,hl⟩
  apply embedding_of_blocks hH h (Nat.lt_succ_self _) (B ∘ r)
  intro x
  obtain ⟨j,i,hx⟩ := hc x
  have he : r (Fin.castLE hle j) = j := by simp [r,j.isLt]
  exact ⟨Fin.castLE hle j,i,by rw [Function.comp_apply,he]; exact hx⟩

end ANNS.GreeneWu
