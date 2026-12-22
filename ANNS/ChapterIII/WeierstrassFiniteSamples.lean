module

public import ANNS.ChapterIII.WeierstrassInduction

/-! # Finite samples at distinct real parameters

A finite subcover fixes the vectors first. The open sets of admissible
times then allow each new sample to avoid all the previously chosen times.
-/

@[expose] public section
noncomputable section

open Set Topology
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

private theorem distinct_times {J : Type} (V : J → Set ℝ) (hv : ∀ j, (V j).Infinite)
    (D : Finset J) : ∃ t : J → ℝ, (∀ i ∈ D, t i ∈ V i) ∧ InjOn t (D : Set J) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert a D ha ih =>
    obtain ⟨t,ht,hi⟩ := ih
    obtain ⟨s,hs,hs'⟩ := (hv a).exists_notMem_finite (D.finite_toSet.image t)
    let g (j : J) := if j = a then s else t j
    have ga : g a = s := by simp [g]
    have gd (j : J) (hj : j ∈ D) : g j = t j :=
      by simp [g,show j ≠ a from fun he => ha (he ▸ hj)]
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with hj | hj
      · rw [hj,ga]
        exact hs
      rw [gd _ hj]
      exact ht j hj
    intro i hi' j hj' he
    change i ∈ insert a D at hi'
    change j ∈ insert a D at hj'
    rcases Finset.mem_insert.mp hi' with hia | hid <;>
      rcases Finset.mem_insert.mp hj' with hja | hjd
    · exact hia.trans hja.symm
    · rw [hia,ga,gd j hjd] at he
      exact (hs' ⟨j,hjd,he.symm⟩).elim
    · rw [hja,ga,gd i hid] at he
      exact (hs' ⟨i,hid,he⟩).elim
    rw [gd i hid,gd j hjd] at he
    exact hi hid hjd he

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    {K : Set X} {r : ℝ} {P : X → ℝ → E → Prop}

theorem finite_samples (hk : IsCompact K)
    (h : ∀ x ∈ K, ∃ (U : Set X) (V : Set ℝ) (v : E),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ V.Nonempty ∧ ‖v‖ < r ∧
        ∀ y ∈ U, ∀ s ∈ V, P y s v) :
    ∃ (I : Type) (_ : Finite I) (t : I → ℝ) (v : I → E),
      Function.Injective t ∧ (∀ i, ‖v i‖ < r) ∧ ∀ x ∈ K, ∃ i, P x (t i) (v i) := by
  choose U V v hu hx hv hn hr hp using fun x : K => h x.val x.property
  obtain ⟨D,hD⟩ := hk.elim_finite_subcover U hu (fun x h' =>
    mem_iUnion.mpr ⟨⟨x,h'⟩,hx ⟨x,h'⟩⟩)
  have hinf (i : K) : (V i).Infinite := by
    obtain ⟨s,hs⟩ := hn i
    exact infinite_of_mem_nhds s ((hv i).mem_nhds hs)
  obtain ⟨t,ht,hi⟩ := distinct_times V hinf D
  refine ⟨↥D,inferInstance,fun i => t i.val,fun i => v i.val,?_,fun i => hr i.val,?_⟩
  · intro i j he
    exact Subtype.ext (hi i.property j.property he)
  intro x h'
  obtain ⟨i,hi',hxi⟩ := mem_iUnion₂.mp (hD h')
  exact ⟨⟨i,hi'⟩,hp i x hxi (t i) (ht i hi')⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
