module

public import ANNS.ChapterIII.LabelProjection
public import ANNS.ChapterIII.PrismExistence

/-! # A product in which only finitely many marginals vary -/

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


open Descent

theorem exists_sparse_chain {B : ∀ j, Finset (ι j)} {x : ∀ j, ι j → ℝ}
    (hx : ∀ j, Carried (x j) (B j)) {K : Finset J} (hn : K.Nonempty)
    (hK : ∀ j ∉ K, (B j).card ≤ 1) :
    ∃ s w, Sorted s ∧ (∀ j, projected s j ⊆ B j) ∧ w ∈ closedFace s ∧ marginal s w = x := by
  let : Nonempty K := hn.to_subtype
  let A := (j : K) → ι j.val
  let o := fun j => (hx j).nonempty.choose
  let f (u : A) (j : J) := if h : j ∈ K then u ⟨j,h⟩ else o j
  have hf (u : A) (j : J) (hj : j ∈ K) : f u j = u ⟨j,hj⟩ := dite_eq_left hj
  have hi : Injective f := by
    intro u v h
    funext j
    exact (hf u _ j.property).symm.trans ((congrFun h _).trans (hf v _ j.property))
  have hm : Monotone f := by
    intro u v h j
    by_cases hj : j ∈ K
    · rw [hf u j hj,hf v j hj]
      exact h _
    simp [f,hj]
  obtain ⟨s,w,hs,hp,hw,he⟩ := exists_chain (ι := fun j : K => ι j.val) (fun j => hx j.val)
  have ha : ∀ j, projected (s.image f) j ⊆ B j := by
    intro j a h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    by_cases hj : j ∈ K
    · rw [hf u _ hj]
      exact hp ⟨j,hj⟩ (Finset.mem_image_of_mem _ hu)
    rw [show f u j = o j from dite_eq_right hj]
    exact (hx j).nonempty.choose_spec
  refine ⟨_,_,?_,ha,push_mem hi.injOn hw,?_⟩
  · intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact (hs a ha b hb).imp (fun h => hm h) (fun h => hm h)
  funext j
  by_cases hj : j ∈ K
  · funext a
    have h := congrFun (congrFun he ⟨j,hj⟩) a
    refine Eq.trans ?_ h
    unfold marginal
    rw [Finset.sum_image hi.injOn]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hf _ _ hj,push_value hi.injOn hu]
  have eq : B j = {o j} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(hx j).nonempty.choose_spec,fun _ h => Finset.card_le_one.mp (hK _ hj) _ h _
      (hx j).nonempty.choose_spec⟩
  have he' := (hx j).1
  have hb := closedFace_mono (ha j) (marginal_face (push_mem hi.injOn hw) j)
  rw [eq] at he' hb
  exact single_unique hb he'

end ANNS.ChapterIII.Triangulations.Prism
