module

public import ANNS.ChapterIII.MeshContract

/-! # The sequence of relative subdivisions -/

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


def Stages (L : ℕ → Triangulation X X) (G : Set (Set X)) : Prop :=
  ∀ n, Refines (L n) (L (n+1)) G

theorem exists_stages [T2Space X] (T : Triangulation X ι) (G : Set (Set X)) :
    ∃ L, Stages L G ∧ ∀ n, ∀ {x y}, Shared (L n) x y → Shared T x y := by
  let A := {U : Triangulation X X // Anchored U}
  have h (U : A) : ∃ V : A, Refines U.val V.val G := by
    obtain ⟨V,hv⟩ := subdivide U.val (Safe U.val G)
    exact ⟨⟨V,hv.anchored⟩,U.property,hv⟩
  choose f hf using h
  obtain ⟨U,hu⟩ := subdivide T ∅
  let W : ℕ → A := Nat.rec ⟨U,hu.anchored⟩ (fun _ V => f V)
  refine ⟨fun n => (W n).val,fun n => hf (W n),?_⟩
  intro n
  induction n with
  | zero => exact fun h => hu.shared h
  | succ n ih => exact fun h => ih ((hf (W n)).2.shared h)

omit [Nonempty X] [TopologicalSpace X] in
theorem length_flag (h : Chain σ) (hl : ∀ t ∈ σ, t ⊆ s) : σ.card ≤ s.card := by
  let f (t : Finset X) := t.card - 1
  have hi : InjOn f σ := by
    intro u hu v hv he
    have := Finset.card_pos.mpr (h.ne _ hu)
    have := Finset.card_pos.mpr (h.ne _ hv)
    unfold f at he
    exact Finset.Subset.antisymm (h.sub hu hv (by omega)) (h.sub hv hu (by omega))
  have hs : σ.image f ⊆ Finset.range s.card := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    have := Finset.card_le_card (hl _ hu)
    have := Finset.card_pos.mpr (h.ne _ hu)
    rw [Finset.mem_range]
    unfold f
    omega
  simpa [Finset.card_image_of_injOn hi] using Finset.card_le_card hs

theorem Refines.step (h : Refines T U G) (hr : r ∈ U.complex.faces)
    (hn : ¬ Guard (Safe U G) r) :
    ∃ s ∈ T.complex.faces, ¬ Guard (Safe T G) s ∧ r.card ≤ s.card ∧
      patch U r ⊆ patch T s ∧
      ∀ f : X → ℝ, Interpolates T f → ∀ k d, s.card ≤ k → 0 ≤ d → Osc f s d →
        Osc f r (rate k * d) := by
  obtain ⟨x,hx⟩ := exists_interior hr
  obtain ⟨σ,w,hg,hf,hw,he,_,e⟩ := h.2.obtain_flag hx
  subst r
  obtain ⟨hc,hu⟩ := h.unsafe hg hf hn
  obtain ⟨s,hs,hl⟩ := hc.top hw.nonempty
  have ha : x ∈ patch T s := by
    change (T.homeomorph x).val ∈ closedFace s
    rw [he]
    exact hg.face hw.1 hl
  exact ⟨s,hf s hs,hu s hs,Finset.card_image_le.trans (length_flag hc hl),
    h.2.contained hx ha,fun _ hi _ _ hk hd ho => hi.chain h.1 hc (hf _ hs) hl hd ho hk⟩

theorem Stages.coface (h : Stages L G) (hle : m ≤ n) (hr : r ∈ (L n).complex.faces) :
    ∃ s ∈ (L m).complex.faces, patch (L n) r ⊆ patch (L m) s := by
  induction n,hle using Nat.le_induction generalizing r with
  | base => exact ⟨_,hr,Subset.rfl⟩
  | succ n _ ih =>
    obtain ⟨x,hx⟩ := exists_interior hr
    obtain ⟨t,ht,ht'⟩ := ((L n).homeomorph x).property
    obtain ⟨s,hs,he⟩ := ih ht
    exact ⟨_,hs,((h n).2.contained hx ht').trans he⟩

theorem Stages.persists (h : Stages L G) (hle : m ≤ n) (hs : Fixed (L m) G s) :
    Fixed (L n) G s ∧ ∀ x ∈ patch (L m) s, ((L n).homeomorph x).val = ((L m).homeomorph x).val := by
  induction n,hle using Nat.le_induction with
  | base => exact ⟨hs,fun _ _ => rfl⟩
  | succ n _ ih =>
    obtain ⟨ht,he⟩ := ih
    refine ⟨(h n).fixed ht,?_⟩
    intro x hx
    apply Eq.trans _ (he x hx)
    apply (h n).protected ht.2
    change ((L n).homeomorph x).val ∈ closedFace s
    rw [he x hx]
    exact hx

theorem Stages.coordinates (h : Stages L G) (n : ℕ) (i : X) :
    Interpolates (L n) (fun x => ((L 0).homeomorph x).val i) := by
  induction n with
  | zero => exact (h 0).1.coord i
  | succ n ih => exact ih.refine (h n)

end Adaptive
end ANNS.ChapterIII.Triangulations
