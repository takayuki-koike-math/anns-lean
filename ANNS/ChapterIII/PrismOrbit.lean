module

public import ANNS.ChapterIII.PrismPermutation

/-! # Simplicial quotients of products by groups of coordinate permutations -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Prism

open Motion
variable {J : Type} {G : Subgroup (Equiv.Perm J)} {π : Equiv.Perm J}
    {u v : J → ι} {s : Finset (J → ι)} {w : (J → ι) → ℝ}


variable [LinearOrder ι] [Finite J] [Nonempty J]
    {T : Triangulation X ι} {U : Triangulation (J → X) (J → ι)}
    (h : Fits (ι := fun _ : J => ι) (X := fun _ => X) (fun _ => T) U)
    {Y : Type} {q : (J → X) → Y}

include h in
omit [Finite J] in
theorem Fits.permute (π : Equiv.Perm J) (x : J → X) :
    move (act ι π) (U.homeomorph x).val = (U.homeomorph (x ∘ π.symm)).val := by
  obtain ⟨s,_,hs⟩ := exists_face (U.homeomorph x).property
  obtain ⟨t,_,ht⟩ := exists_face (U.homeomorph (x ∘ π.symm)).property
  obtain ⟨h₁,h₂⟩ := h x s hs
  obtain ⟨h₃,h₄⟩ := h _ t ht
  apply unique (sorted_act π h₁) h₃ (move_closed _ hs.1) ht.1
  funext j
  rw [marginal_act,← h₂,← h₄]
  rfl

include h in
theorem Fits.acts (orb : ∀ x y, q x = q y ↔ ∃ π ∈ G, x ∘ π = y) :
    Acts U q (G.map (act ι)) := by
  constructor
  · rintro _ ⟨π,_,rfl⟩ x
    exact ⟨_,h.permute π x⟩
  · intro x y
    rw [orb]
    constructor
    · rintro ⟨π,hπ,rfl⟩
      exact ⟨_,⟨π⁻¹,G.inv_mem hπ,rfl⟩,h.permute π⁻¹ x⟩
    rintro ⟨_,⟨π,hπ,rfl⟩,he⟩
    rw [h.permute] at he
    exact ⟨π⁻¹,G.inv_mem hπ,U.homeomorph.injective (Subtype.ext he)⟩
  intro s hs
  have hn := (U.complex.isRelLowerSet_faces hs).1
  let p : realization U.complex := ⟨_,s,hs,barycenter_mem s hn⟩
  have hc : Carried (U.homeomorph (U.homeomorph.symm p)).val s := by
    rw [Homeomorph.apply_symm_apply]
    exact ⟨barycenter_mem s hn,fun _ ht => barycenter_pos hn ht⟩
  exact no_folds _ (h _ _ hc).1

end Prism
end ANNS.ChapterIII.Triangulations
