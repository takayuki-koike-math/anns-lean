module

public import Oka.Brick

/-! Local-to-global induction on compact products. A minimal obstruction would be a singleton. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


omit [NormedSpace ℂ V] in
theorem narrow {C : Set (Set V)} (hne : C.Nonempty)
    (hC : IsChain (· ⊆ ·) C) (hc : ∀ t ∈ C, IsCompact t)
    {U : Set V} (ho : IsOpen U) (hU : ⋂₀ C ⊆ U) : ∃ t ∈ C, t ⊆ U := by
  by_contra! hn
  let F := fun t : C => t.val ∩ Uᶜ
  have := hne.to_subtype
  have hd : Directed (· ⊇ ·) F := by
    intro i j
    rcases hC.total i.property j.property with h|h
    · exact ⟨i,Subset.rfl,inter_subset_inter_left _ h⟩
    · exact ⟨j,inter_subset_inter_left _ h,Subset.rfl⟩
  have hk (i : C) : IsCompact (F i) := (hc i i.property).inter_right ho.isClosed_compl
  have he (i : C) : (F i).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (hn i i.property)
    exact ⟨x,hx,hx'⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hd he hk (fun i => (hk i).isClosed)
  exact (mem_iInter.mp hx (Classical.arbitrary C)).2
    (hU (mem_sInter.mpr (fun t ht => (mem_iInter.mp hx ⟨t,ht⟩).1)))

variable {R : Axes V} {K : Set V}

theorem Brick.chain {C : Set (Set V)} (hne : C.Nonempty)
    (hc : ∀ t ∈ C, Brick R t) : Brick R (⋂₀ C) := by
  obtain ⟨s,hs⟩ := hne
  refine ⟨(hc _ hs).compact.of_isClosed_subset
    (isClosed_sInter (fun t ht => (hc t ht).compact.isClosed)) (sInter_subset_of_mem hs),?_,?_⟩
  · intro x hx y hy a b ha hb he
    exact mem_sInter.mpr fun t ht => (hc _ ht).convex (mem_sInter.mp hx _ ht)
      (mem_sInter.mp hy _ ht) ha hb he
  · exact fun i _ hx _ hy => mem_sInter.mpr fun t ht => (hc _ ht).mix i _
      (mem_sInter.mp hx _ ht) _ (mem_sInter.mp hy _ ht)

/-- P is specified by data on a neighbourhood. Its witnesses can be joined
across a cut where every holomorphic germ splits additively. -/
theorem Brick.induct [FiniteDimensional ℂ V] (hK : Brick R K) (P : Set V → Prop)
    (pt : ∀ S ⊆ K, S.Subsingleton → P S)
    (near : ∀ S ⊆ K, Brick R S → P S → ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ T ⊆ U, P T)
    (join : ∀ A ⊆ K, ∀ B ⊆ K, Brick R A → Brick R B →
      Brick R (A ∪ B) → Splits A B → P A → P B → P (A ∪ B)) : P K := by
  by_contra hn
  let bad := {s : Set V | Brick R s ∧ s ⊆ K ∧ ¬ P s}
  have step : ∀ C ⊆ bad, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ t ∈ bad, ∀ s ∈ C, t ⊆ s := by
    intro C hc hd he
    have hh := Brick.chain he (R := R) (fun t ht => (hc ht).1)
    have hs : ⋂₀ C ⊆ K := (sInter_subset_of_mem he.choose_spec).trans (hc he.choose_spec).2.1
    refine ⟨_,⟨hh,hs,?_⟩,fun _ h => sInter_subset_of_mem h⟩
    intro hP
    obtain ⟨U,ho,hu,hp⟩ := near _ hs hh hP
    obtain ⟨t,ht,htu⟩ := narrow he hd (fun _ h => (hc h).1.compact) ho hu
    exact (hc ht).2.2 (hp t htu)
  obtain ⟨s,hs,hm⟩ := zorn_superset_nonempty bad step K ⟨hK,Subset.rfl,hn⟩
  have hh : Brick R s := hm.prop.1
  have hfail : ¬ P s := hm.prop.2.2
  obtain ⟨A,B,ha,hb,has,hbs,he,hsp⟩ := hh.bisect (fun h => hfail (pt s hs h))
  have ok (t) (ht : Brick R t) (hts : t ⊂ s) : P t := by
    by_contra h
    exact hts.2 (hm.le_of_le ⟨ht,hts.1.trans hs,h⟩ hts.1)
  apply hfail
  rw [← he]
  exact join A (has.1.trans hs) B (hbs.1.trans hs) ha hb (he.symm ▸ hh)
    hsp (ok _ ha has) (ok _ hb hbs)

end Oka.Cartan
