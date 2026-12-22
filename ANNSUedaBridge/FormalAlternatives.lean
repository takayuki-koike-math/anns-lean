module

public import ANNSUedaBridge.FactorialGerms

/-! # ANNS IV.3.4. Three alternatives for the map of topological spaces -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace LinearTube
open Topology
theorem three_cases {G E : Type} [TopologicalSpace G] [TopologicalSpace E]
    (r : G → E) (o : Prop) (a : ℝ)
    (per : o → Injective r ∧ DenseRange r ∧ ¬ Surjective r ∧ ¬ IsEmbedding r)
    (onto : ¬ o → Surjective r) (nonneg : ¬o → 0 ≤ a)
    (small : ¬o → a = 0 → ¬ Injective r) (big : ¬o → 0 < a → IsEmbedding r) :
    DenseRange r ∧
      (Surjective r ↔ ¬ o) ∧ (Injective r ↔ o ∨ (¬o ∧ 0 < a)) ∧
      (IsEmbedding r ↔ ¬ o ∧ 0 < a) := by
  by_cases t : o
  · obtain ⟨i,d,s,n⟩ := per t
    exact ⟨d,iff_of_false s (not_not.mpr t),iff_of_true i (Or.inl t),
      iff_of_false n (fun u => u.1 t)⟩
  refine ⟨(onto t).denseRange,iff_of_true (onto t) t,?_⟩
  rcases (nonneg t).eq_or_lt with e|e
  · have n := small t e.symm
    exact ⟨iff_of_false n (fun a => a.elim t (fun b => e.not_lt b.2)),
      iff_of_false (fun i => n i.injective) (fun b => e.not_lt b.2)⟩
  have i := big t e
  exact ⟨iff_of_true i.injective (Or.inr ⟨t,e⟩),iff_of_true i ⟨t,e⟩⟩

end LinearTube
end
end ANNS.ChapterIV.JetTopology
