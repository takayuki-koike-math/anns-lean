module

public import ANNSUedaBridge.FactorialGerms

/-! # ANNS IV.3.4. The analytic-to-formal inclusion in arbitrary coordinates -/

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

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Kazama
namespace LinearTube
namespace PowerGerm
variable {A D T : Opens ℂ} {m i j : ℕ} (hm : 0 < m)

open Topology
variable {G E : Type} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (a : O hm ≃L[ℂ] G) (b : E ≃L[ℂ] (ℕ → ℂ)) (r : G →L[ℂ] E)

theorem transport_288 (h : ∀ x,b (r (a x)) = formal hm x) :
    Injective r ∧ DenseRange r ∧ b.symm factorial ∉ range r ∧ ¬ IsEmbedding r := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y e
    obtain ⟨u,rfl⟩ := a.surjective x
    obtain ⟨v,rfl⟩ := a.surjective y
    apply congrArg a
    apply injective hm
    rw [← h,← h,e]
  · apply (b.symm.surjective.denseRange.comp (dense hm) b.symm.continuous).mono
    rintro _ ⟨x,rfl⟩
    exact ⟨a x,(b.symm_apply_eq.mpr (h x).symm).symm⟩
  · rintro ⟨y,e⟩
    obtain ⟨x,rfl⟩ := a.surjective y
    exact factorial_not_mem hm ⟨x,(h x).symm.trans
      ((congrArg b e).trans (b.apply_symm_apply _))⟩
  · intro i
    have z : (b ∘ r ∘ a) = ⇑(formal hm) := funext h
    exact not_embedding hm (z ▸ b.toHomeomorph.isEmbedding.comp
      (i.comp a.toHomeomorph.isEmbedding))

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
