module

public import ANNS.ChapterIII.MeshStages

/-! # Local control of shrinking simplices without a global dimension bound -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adaptive

open Nested CWBridge Descent

variable {T U : Triangulation X X} {x y : X} {s t r : Finset X} {G : Set (Set X)}
    {σ τ : Finset (Finset X)} {w z : Finset X → ℝ}

variable [Nonempty X] {L : ℕ → Triangulation X X} {m n : ℕ}


open Filter

omit [Nonempty X] in
theorem unit_bound (T : Triangulation X X) (s : Finset X) (i : X) :
    Osc (fun y => (T.homeomorph y).val i) s 1 := by
  intro u _ v _
  obtain ⟨a,_,hu⟩ := (T.homeomorph u).property
  obtain ⟨_,_,hv⟩ := (T.homeomorph v).property
  refine (sub_le_self _ (hv.1 i)).trans ?_
  by_cases hi : i ∈ a
  · exact (Finset.single_le_sum (fun j _ => hu.1 j) hi).trans_eq hu.2.2
  change (T.homeomorph u).val i ≤ 1
  rw [hu.2.1 i hi]
  exact zero_le_one

theorem Stages.mesh (h : Stages L G) (ht : t ∈ (L n).complex.faces)
    (hn : ¬ Guard (Safe (L n) G) t) :
    ∃ s ∈ (L 0).complex.faces, t.card ≤ s.card ∧ patch (L n) t ⊆ patch (L 0) s ∧
      ∀ k, s.card ≤ k → ∀ i, Osc (fun y => ((L 0).homeomorph y).val i) t (rate k ^ n) := by
  induction n generalizing t with
  | zero =>
    exact ⟨t,ht,le_rfl,Subset.rfl,fun _ _ i => by rw [pow_zero]; exact unit_bound _ _ i⟩
  | succ n ih =>
    obtain ⟨r,hr,hr',hle,hs,hf⟩ := (h n).step ht hn
    obtain ⟨s,ha,hb,hc,hd⟩ := ih hr hr'
    refine ⟨s,ha,hle.trans hb,hs.trans hc,?_⟩
    intro k hk i
    rw [pow_succ']
    exact hf _ (h.coordinates n i) k _ (hb.trans hk) (pow_nonneg (rate_pos _) _) (hd _ hk i)

omit [Nonempty X] in
theorem uniform (T : Triangulation X X) {V : Set X} (hv : V ∈ 𝓝 x) (k : ℕ) :
    ∃ n : ℕ, ∀ y, (∀ i, dist ((T.homeomorph y).val i) ((T.homeomorph x).val i)
      ≤ rate k ^ n + rate k ^ n) → y ∈ V := by
  by_contra he
  push Not at he
  choose y hy hn using he
  have ht : Tendsto (fun n => rate k ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (rate_pos _) (rate_lt _)
  have h : Tendsto (fun n => T.homeomorph (y n)) atTop (𝓝 (T.homeomorph x)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => hy n i) (by simpa using ht.add ht)
  have h' : Tendsto y atTop (𝓝 x) := by
    simpa [Function.comp_def] using (T.homeomorph.symm.continuous.tendsto _).comp h
  obtain ⟨n,hv⟩ := (h'.eventually (eventually_mem_set.mpr hv)).exists
  exact hn n hv

omit [Nonempty X] in
theorem bound_near (T : Triangulation X X) (x : X) :
    ∃ V ∈ 𝓝 x, ∃ k : ℕ, ∀ s ∈ T.complex.faces, ∀ y ∈ V, y ∈ patch T s → s.card ≤ k := by
  obtain ⟨V,hv,hf⟩ := T.locallyFinite.preimage_continuous T.homeomorph.continuous x
  refine ⟨V,hv,∑ s ∈ hf.toFinset, s.val.card,?_⟩
  intro s hs y hy hy'
  exact Finset.single_le_sum (f := fun s : T.complex.faces => s.val.card)
    (fun _ _ => Nat.zero_le _) (hf.mem_toFinset.mpr (show (⟨s,hs⟩ : T.complex.faces) ∈ _ from
      ⟨y,hy',hy⟩))

theorem Stages.close (h : Stages L G) {V : Set X} {k : ℕ}
    (hk : ∀ s ∈ (L 0).complex.faces, ∀ y ∈ V, y ∈ patch (L 0) s → s.card ≤ k)
    (ht : t ∈ (L n).complex.faces) (hn : ¬ Guard (Safe (L n) G) t)
    (hx : x ∈ V) (hm : x ∈ patch (L n) t) (hy : y ∈ patch (L n) t) (i : X) :
    dist (((L 0).homeomorph y).val i) (((L 0).homeomorph x).val i) ≤ rate k ^ n := by
  obtain ⟨s,hs,_,hl,hf⟩ := h.mesh ht hn
  have ho := hf k (hk s hs x hx (hl hm)) i
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨(h.coordinates n i).diff ht ho hy hm,(h.coordinates n i).diff ht ho hm hy⟩

end Adaptive
end ANNS.ChapterIII.Triangulations
