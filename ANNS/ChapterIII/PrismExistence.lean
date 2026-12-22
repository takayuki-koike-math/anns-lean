module

public import ANNS.ChapterIII.PrismWeights

/-! # Every tuple of simplex points is a projection of a point on a chain -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.Prism

variable {J : Type} {ι : J → Type} [∀ j, LinearOrder (ι j)]
    {s t : Finset (∀ j, ι j)} {w z : (∀ j, ι j) → ℝ}


variable {B : ∀ j, Finset (ι j)} {p : ∀ j, ι j → ℝ} {c : ℝ}

structure Coupled (B : ∀ j, Finset (ι j)) (p : ∀ j, ι j → ℝ) (c : ℝ)
    (s : Finset (∀ j, ι j)) (w : (∀ j, ι j) → ℝ) : Prop where
  chain : Sorted s
  mem : ∀ u ∈ s, ∀ j, u j ∈ B j
  nonneg : ∀ u, 0 ≤ w u
  off : ∀ u, u ∉ s → w u = 0
  total : ∑ u ∈ s, w u = c
  projects : marginal s w = p

theorem Coupled.addPoint {v : ∀ j, ι j} {δ : ℝ}
    {D : ∀ j, Finset (ι j)} {q : ∀ j, ι j → ℝ}
    (h : Coupled D q (c - δ) s w)
    (hd : 0 < δ) (hv : ∀ j, v j ∈ B j) (hs : ∀ j, D j ⊆ B j)
    (hl : ∀ j, ∀ a ∈ D j, v j ≤ a) (hn : ∃ j, v j ∉ D j)
    (he : ∀ j a, (if v j = a then δ else 0) + q j a = p j a) :
    ∃ s w, Coupled B p c s w := by
  have hx : v ∉ s := by
    obtain ⟨j,hj⟩ := hn
    exact fun e => hj (h.mem v e j)
  let z (u : ∀ j, ι j) := if u = v then δ else w u
  have hz (u : ∀ j, ι j) (hu : u ∈ s) : z u = w u :=
    ite_eq_right (show u ≠ v from fun e => hx (e ▸ hu))
  have hz' : z v = δ := ite_eq_left rfl
  refine ⟨insert v s,z,?_,?_,fun u => ite_nonneg hd.le (h.nonneg u),?_,?_,?_⟩
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl|hxs
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · exact Or.inl le_rfl
      exact Or.inl (fun j => hl j _ (h.mem _ hy j))
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact Or.inr (fun j => hl j _ (h.mem _ hxs j))
    exact h.chain x hxs y hy
  · intro x hx j
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hv _
    exact hs _ (h.mem x hx j)
  · intro x hx
    rw [Finset.mem_insert,not_or] at hx
    simp [z,hx.1,h.off _ hx.2]
  · rw [Finset.sum_insert hx,hz',Finset.sum_congr rfl hz,h.total]
    ring
  funext j a
  unfold marginal
  rw [Finset.sum_insert hx,hz',← he j a,← h.projects]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [hz u hu]

variable [Fintype J] [Nonempty J]

theorem Mass.coupling {B : ∀ j, Finset (ι j)} {p : ∀ j, ι j → ℝ} {c : ℝ}
    (h : Mass B p c) : ∃ s w, Coupled B p c s w := by
  by_cases hc : c = 0
  · have hb (j : J) : B j = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun hj => (h.positive hj).ne hc.symm)
    refine ⟨∅,fun _ => 0,by simp [Sorted],by simp,fun _ => le_rfl,fun _ _ => rfl,
      by simp [hc],?_⟩
    funext j a
    simp [marginal,h.off j a (by rw [hb]; simp)]
  obtain ⟨v,δ,D,q,hd,hv,hs,hl,hn,hlower,hq,he⟩ := h.step hc
  obtain ⟨s,w,hw⟩ := hq.coupling
  exact hw.addPoint hd hv hs hl hn he
termination_by ∑ j, (B j).card
decreasing_by exact hlower

theorem exists_chain {x : ∀ j, ι j → ℝ} (hx : ∀ j, Carried (x j) (B j)) :
    ∃ s w, Sorted s ∧ (∀ j, projected s j ⊆ B j) ∧ w ∈ closedFace s ∧ marginal s w = x := by
  have h : Mass B x 1 := ⟨fun j => (hx j).2,fun j => (hx j).1.2.1,fun j => (hx j).1.2.2⟩
  obtain ⟨s,w,hw⟩ := h.coupling
  refine ⟨s,w,hw.chain,?_,⟨hw.nonneg,hw.off,hw.total⟩,hw.projects⟩
  intro j a ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  exact hw.mem _ hu _

end ANNS.ChapterIII.Triangulations.Prism
