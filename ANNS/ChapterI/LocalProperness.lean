module

public import ANNS.Foundations

/-! # ANNS I.3.17: proper restriction near a compact fiber -/

@[expose] public section

open Set Metric

namespace ANNS.ChapterI

/-- ANNS Lemma I.3.17. The last clause spells out properness in the book's sense:
every compact subset of the target ball has compact inverse image under the restriction.
It is expressed in the ambient spaces, avoiding implicit changes of subspace type. -/
theorem lemma_3_17 {Y Z : Type*} [TopologicalSpace Y] [T2Space Y]
    [WeaklyLocallyCompactSpace Y] [MetricSpace Z]
    {f : Y → Z} (hf : Continuous f) (hopen : IsOpenMap f)
    {z₀ : Z} (hz₀ : z₀ ∈ range f) (hcompact : IsCompact (f ⁻¹' {z₀})) :
    ∃ (V : Set Y) (δ : ℝ), IsOpen V ∧ 0 < δ ∧ f ⁻¹' {z₀} ⊆ V ∧
      f '' V = ball z₀ δ ∧
      ∀ K : Set Z, K ⊆ ball z₀ δ → IsCompact K → IsCompact (V ∩ f ⁻¹' K) := by
  obtain ⟨U,hU,hfiber,hcl⟩ := exists_isOpen_superset_and_isCompact_closure hcompact
  have hbd : IsCompact (frontier U) := hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hzout : z₀ ∉ f '' frontier U := by
    rintro ⟨y,hy,hyz⟩
    have hyU : y ∈ U := hfiber (by simpa using hyz)
    exact (hU.frontier_eq ▸ hy).2 hyU
  have hzin : z₀ ∈ f '' U := by
    obtain ⟨y,hy⟩ := hz₀
    exact ⟨y,hfiber (by simpa using hy),hy⟩
  have hnbhd : IsOpen (f '' U \ f '' frontier U) :=
    (hopen U hU).sdiff (hbd.image hf).isClosed
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hnbhd z₀ ⟨hzin,hzout⟩
  let V := U ∩ f ⁻¹' ball z₀ δ
  refine ⟨V,δ,hU.inter (isOpen_ball.preimage hf),hδ,?_,?_,?_⟩
  · intro y hy
    refine ⟨hfiber hy,?_⟩
    have hyz : f y = z₀ := hy
    simp [hyz,hδ]
  · apply Subset.antisymm
    · rintro z ⟨y,hy,rfl⟩
      exact hy.2
    · intro z hz
      obtain ⟨y,hy,hyz⟩ := (hball hz).1
      exact ⟨y,⟨hy,by simpa [hyz] using hz⟩,hyz⟩
  · intro K hK hKc
    have heq : V ∩ f ⁻¹' K = closure U ∩ f ⁻¹' K := by
      apply Subset.antisymm
      · intro y hy
        exact ⟨subset_closure hy.1.1,hy.2⟩
      · intro y hy
        have hfy := hball (hK hy.2)
        have hyU : y ∈ U := by
          by_contra hn
          have hybd : y ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hy.1,hn⟩
          exact hfy.2 ⟨y,hybd,rfl⟩
        exact ⟨⟨hyU,hK hy.2⟩,hy.2⟩
    rw [heq]
    exact hcl.inter_right (hKc.isClosed.preimage hf)

end ANNS.ChapterI
