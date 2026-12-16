module

public import Oka.CutFrechet

/-! Simultaneous validity of closed linear conditions along a countably generated filter. The neighbourhood is independent of the vector. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E : Type} [AddCommGroup E] [Module ℝ E] [MetricSpace E]
variable [CompleteSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem covered (P : Submodule ℝ E) (hp : IsClosed (P : Set E))
    (Q : ℕ → Submodule ℝ E) (hq : ∀ n, IsClosed (Q n : Set E))
    (h : ∀ x ∈ P, ∃ n, x ∈ Q n) : ∃ n, P ≤ Q n := by
  let _ : CompleteSpace P := hp.isComplete.completeSpace_coe
  let S (n : ℕ) : Submodule ℝ P := (Q n).comap P.subtype
  have hs (n : ℕ) : IsClosed (S n : Set P) := (hq n).preimage continuous_subtypeVal
  have e : (⋃ n, (S n : Set P)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := h x.val x.property
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed hs e
  exact ⟨n,Submodule.comap_subtype_eq_top.mp ((S n).eq_top_of_nonempty_interior' hn)⟩

theorem uniform {α : Type} {l : Filter α} [l.IsCountablyGenerated]
    (P : Submodule ℝ E) (hp : IsClosed (P : Set E))
    (Q : α → Submodule ℝ E) (hq : ∀ y, IsClosed (Q y : Set E))
    (h : ∀ x ∈ P, ∀ᶠ y in l, x ∈ Q y) : ∀ᶠ y in l, P ≤ Q y := by
  obtain ⟨u,hu,b⟩ := l.basis_sets.exists_antitone_subbasis
  let S (n : ℕ) := ⨅ y : u n, Q y.val
  have hs (n : ℕ) : IsClosed (S n : Set E) := by
    unfold S
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun y => hq _
  have e (x) (hx : x ∈ P) : ∃ n, x ∈ S n := by
    obtain ⟨n,_,hn⟩ := b.toHasBasis.mem_iff.mp (h x hx)
    exact ⟨n,(Submodule.mem_iInf _).mpr (fun y => hn y.property)⟩
  obtain ⟨n,hn⟩ := covered P hp S hs e
  filter_upwards [hu n] with y hy
  exact hn.trans (iInf_le _ (⟨y,hy⟩ : u n))
end Oka.Grauert.Uniformity
