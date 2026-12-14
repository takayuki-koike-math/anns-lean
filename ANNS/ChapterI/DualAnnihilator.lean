module

public import ANNS.ChapterI.DualPairs
public import ANNS.ChapterI.FrechetQuotient

/-! # Annihilators and the weak-star closure of a transpose range

These results supply the separation step in ANNS I.6.48. Separation of a
closed subspace uses Hahn–Banach on its Hausdorff quotient. The weak
representation theorem identifies every weak-star continuous functional
with evaluation at a vector of the original space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.DualPair

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- A continuous functional separating a point from a closed complex subspace. -/
theorem separating_submodule [PolynormableSpace ℂ E] [IsTopologicalAddGroup E]
    (S : Submodule ℂ E) (hS : IsClosed (S : Set E)) {x : E} (hx : x ∉ S) :
    ∃ l : StrongDual ℂ E, (∀ y ∈ S, l y = 0) ∧ l x = 1 := by
  let : PolynormableSpace ℂ (E ⧸ S) :=
    (ANNS.Frechet.quotient_withSeminorms (PolynormableSpace.withSeminorms ℂ E) S).toPolynormableSpace
  let := hS
  have hq : S.mkQ x ≠ 0 := fun h ↦ hx ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨l, hl⟩ := exists_dual_eq_one hq
  refine ⟨l.comp S.mkQL, ?_, hl⟩
  intro y hy
  change l (S.mkQ y) = 0
  rw [show S.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hy, map_zero]

/-- The transpose, with the actual weak-star topologies on its source and target. -/
def weakTranspose (f : E →L[ℂ] F) : WeakDual ℂ F →ₗ[ℂ] WeakDual ℂ E where
  toFun l := l.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem weakTranspose_apply (f : E →L[ℂ] F) (l : WeakDual ℂ F) (x : E) :
    weakTranspose f l x = l (f x) := rfl

/-- The annihilator is defined inside the weak dual, not the strong dual topology. -/
def weakAnnihilator (S : Submodule ℂ E) : Submodule ℂ (WeakDual ℂ E) where
  carrier := {l | ∀ x ∈ S, l x = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {l k} hl hk := fun x hx ↦ by
    change l x + k x = 0
    rw [hl x hx, hk x hx, add_zero]
  smul_mem' c l hl := fun x hx ↦ by
    change c • l x = 0
    rw [hl x hx, smul_zero]

theorem weakAnnihilator_closed (S : Submodule ℂ E) :
    IsClosed (weakAnnihilator S : Set (WeakDual ℂ E)) := by
  change IsClosed {l : WeakDual ℂ E | ∀ x ∈ S, l x = 0}
  simp only [ofPred_forall]
  apply isClosed_biInter
  intro x hx
  exact isClosed_eq (WeakBilin.eval_continuous (topDualPairing ℂ E) x) continuous_const

theorem transpose_range_le_annihilator (f : E →L[ℂ] F) :
    (weakTranspose f).range ≤ weakAnnihilator f.ker := by
  rintro _ ⟨l, rfl⟩ x hx
  change l (f x) = 0
  rw [show f x = 0 from hx, map_zero]

/-- The closure of the transpose range is exactly the annihilator of the kernel. -/
theorem closure_transpose_range [PolynormableSpace ℂ F] [T2Space F]
    (f : E →L[ℂ] F) :
    (weakTranspose f).range.topologicalClosure = weakAnnihilator f.ker := by
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ (transpose_range_le_annihilator f)
      (weakAnnihilator_closed f.ker)
  · intro l hl
    by_contra hn
    let : PolynormableSpace ℂ (WeakDual ℂ E) :=
      (topDualPairing ℂ E).weakBilin_withSeminorms.toPolynormableSpace
    obtain ⟨g, hg, hgl⟩ := separating_submodule (weakTranspose f).range.topologicalClosure
      (Submodule.isClosed_topologicalClosure _) hn
    obtain ⟨x, hx⟩ := (topDualPairing ℂ E).dualEmbedding_surjective g
    have hfx : f x = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := exists_dual_eq_one hne
      have hz := hg (weakTranspose f k)
        ((weakTranspose f).range.le_topologicalClosure ⟨k, rfl⟩)
      rw [← hx] at hz
      exact one_ne_zero (hk.symm.trans hz)
    have hz := hl x hfx
    rw [← hx] at hgl
    exact zero_ne_one (hz.symm.trans hgl)

end ANNS.DualPair
