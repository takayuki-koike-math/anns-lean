module

public import ANNS.ChapterI.GreeneCharts

/-! # I.8.66 — a global injective immersion in the prescribed closed bounds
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

omit [LocallyCompactSpace M] in
theorem residual_injective_immersion [BaireSpace H] (h : Separates E H) (hs : Detects S)
    (hk : 2*finrank ℝ E < k) (a : Fin k → H) :
    ∀ᶠ p in residual (Box (ev H) S k),Injective (realize (a+p.val)) ∧
      Manifold.IsImmersion 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) ∞ (realize (a+p.val)) := by
  obtain ⟨s,hc,hh⟩ := isOpen_iUnion_countable (fun x : M ↦ (chartAt E x).source)
    (fun x ↦ (chartAt E x).open_source)
  have hcvr (x : M) : ∃ i : s,x ∈ (chartAt E i.val).source := by
    have hx : x ∈ ⋃ i ∈ s,(chartAt E i).source := by
      rw [hh]
      exact mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨i,hi⟩,he⟩
  let := hc.to_subtype
  filter_upwards [eventually_countable_forall.mpr (fun i : s ↦
    eventually_countable_forall.mpr (fun j : s ↦ generic_ne h hs hk a i.val j.val)),
    eventually_countable_forall.mpr (fun i : s ↦ generic_immersion_at h hs hk a i.val)]
      with p hp hq
  constructor
  · intro x y he
    obtain ⟨i,hi⟩ := hcvr x
    obtain ⟨j,hj⟩ := hcvr y
    exact by_contra (fun hx ↦ hp i j x hi y hj hx he)
  · refine Manifold.IsImmersionOfComplement.isImmersion (F := Extra E (Fin k → ℝ)) ?_
    intro x
    obtain ⟨i,hi⟩ := hcvr x
    exact hq i x hi

theorem perturb (hH : IsClosed (H : Set C(M,ℝ))) (h : Separates E H)
    (hs : Detects S) (h₀ : 0 ∈ S) (hk : 2*finrank ℝ E < k) (a : Fin k → H) :
    ∃ p ∈ Box (ev H) S k,Injective (realize (a+p)) ∧
      Manifold.IsImmersion 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) ∞ (realize (a+p)) := by
  let : IsCompletelyMetrizableSpace H := hH.isCompletelyMetrizableSpace
  let : BaireSpace (Box (ev H) S k) := box_baire hH S
  let : Nonempty (Box (ev H) S k) := ⟨⟨0,zero_box _ _ h₀⟩⟩
  obtain ⟨p,hp⟩ := (dense_of_mem_residual (residual_injective_immersion h hs hk a)).nonempty
  exact ⟨p.val,p.property,hp⟩

end ANNS.GreeneWu
