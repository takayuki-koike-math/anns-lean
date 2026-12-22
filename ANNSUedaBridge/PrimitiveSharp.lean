module

public import ANNSUedaBridge.PrimitiveCost

/-! # ANNS IV.3.5–9. Near minimizers, empty suprema, and the converse obstruction -/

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
namespace Best
variable {A : Type*} {G : Type*}
namespace Problem
variable (P : Problem A G) {g : G} {a : A} {K : ℝ}

theorem kappa_empty (h : ∀ g ∈ P.exactSet, P.target g = 0) : P.kappa = 0 := by
  have q : P.ratios = {0} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr P.zero_ratio)
    rintro x (rfl|⟨g,hg,t,_⟩)
    · exact mem_singleton _
    exact (t.ne (h g hg).symm).elim
  rw [kappa,q,csSup_singleton]

theorem nonempty_costs (h : P.FiniteCost) (hg : g ∈ P.exactSet) :
    (P.costs g).Nonempty := by
  obtain ⟨_,_,u⟩ := h
  obtain ⟨a,t,_⟩ := u g hg
  exact ⟨_,P.cost_mem t⟩

theorem near (h : P.FiniteCost) (hg : g ∈ P.exactSet) (hk : P.price g < K) :
    ∃ a, P.primitive g a ∧ P.source a < K := by
  obtain ⟨_,⟨a,f,rfl⟩,e⟩ := exists_lt_of_csInf_lt (P.nonempty_costs h hg) hk
  exact ⟨a,f,e⟩

theorem any_larger (h : P.FiniteCost) (hk : P.C < K) : P.Bound K := by
  intro g hg
  rcases (P.target_nonneg g hg).eq_or_lt with t|t
  · obtain ⟨c,_,u⟩ := h
    obtain ⟨a,ha,b⟩ := u g hg
    refine ⟨a,ha,?_⟩
    simpa only [← t,mul_zero] using b
  obtain ⟨a,ha,b⟩ := P.near h hg ((P.price_bound h hg t).trans_lt
    (mul_lt_mul_of_pos_right hk t))
  exact ⟨a,ha,b.le⟩

/-- The factor two uses no attainment of the infimum and no linear selection. -/
theorem lemma_3_5 (h : P.FiniteCost) : P.Bound (2 * P.C) :=
  P.any_larger h (by simpa using mul_lt_mul_of_pos_right (one_lt_two : (1:ℝ) < 2) P.pos)

/-- If the claimed constant is too small then a single exact class
already witnesses failure, even after adding arbitrary global sections. -/
theorem obstruct (hp : 0 ≤ K) (hk : K < P.kappa) :
    ∃ g ∈ P.exactSet, 0 < P.target g ∧
      ∀ a, P.primitive g a → K * P.target g < P.source a := by
  obtain ⟨_,t,e⟩ := exists_lt_of_lt_csSup ⟨0,P.zero_ratio⟩ hk
  rcases t with rfl|⟨g,hg,u,rfl⟩
  · exact (hp.not_gt e).elim
  exact ⟨g,hg,u,fun _ ha => ((lt_div_iff₀ u).mp e).trans_le (P.price_le ha)⟩

theorem witness (hc : 1 < P.C) :
    ∃ g ∈ P.exactSet, 0 < P.target g ∧
      ∀ a, P.primitive g a → (P.C / 2) * P.target g < P.source a := by
  apply P.obstruct (half_pos P.pos).le
  have e : 1 < P.kappa := (lt_max_iff.mp hc).resolve_left (lt_irrefl _)
  rw [C,max_eq_right e.le]
  exact half_lt_self (zero_lt_one.trans e)

end Problem
end Best
end
end ANNS.ChapterIV.JetTopology
