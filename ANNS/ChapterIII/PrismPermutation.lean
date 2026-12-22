module

public import ANNS.ChapterIII.OrbitCriterion
public import ANNS.ChapterIII.PrismProduct

/-! # Permuting factors of a staircase triangulation -/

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


def act (ι : Type) : Equiv.Perm J →* Equiv.Perm (J → ι) where
  toFun π := Equiv.arrowCongr π (Equiv.refl _)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem act_apply (π : Equiv.Perm J) (u : J → ι) : act ι π u = u ∘ π.symm := rfl

variable [LinearOrder ι]

theorem sorted_act (π : Equiv.Perm J) (h : Sorted s) : Sorted (lift (act ι π) s) := by
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
  exact (h v hv u hu).imp (fun h j => h (π.symm j)) (fun h j => h (π.symm j))

theorem marginal_act (π : Equiv.Perm J) (s : Finset (J → ι))
    (w : (J → ι) → ℝ) (j : J) :
    marginal (lift (act ι π) s) (move (act ι π) w) j = marginal s w (π.symm j) := by
  funext a
  unfold marginal
  rw [Equiv.finsetCongr_apply,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro v _
  change (if act ι π v j = a then move (act ι π) w (act ι π v) else 0) = _
  rw [move_at]
  rfl

variable [Finite J]

theorem no_increase (π : Equiv.Perm J) (h : u ≤ u ∘ π) : u ∘ π = u := by
  let := Fintype.ofFinite J
  funext j
  let B := Finset.univ.filter (fun i => u i ≤ u j)
  have hs : B.image π.symm ⊆ B := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    have he : u (π.symm k) ≤ u k := by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (π.symm k)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans (Finset.mem_filter.mp hk).2⟩
  have he := Finset.eq_of_subset_of_card_le hs
    (Finset.card_image_of_injective B π.symm.injective).ge
  have hj : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
  obtain ⟨k,hk,hk'⟩ := Finset.mem_image.mp (show j ∈ B.image π.symm by rw [he]; exact hj)
  have he' : π j = k := by rw [← hk',Equiv.apply_symm_apply]
  apply le_antisymm _ (h j)
  rw [Function.comp_apply,he']
  exact (Finset.mem_filter.mp hk).2

theorem no_folds (G : Subgroup (Equiv.Perm J)) (h : Sorted s) :
    Separate (G.map (act ι)) s := by
  rintro _ ⟨π,_,rfl⟩ v hv he
  rcases h v hv _ he with h|h
  · exact no_increase _ h
  have he' : v ≤ v ∘ π := by
    intro i
    simpa only [act_apply,Function.comp_apply,Equiv.symm_apply_apply] using h (π i)
  have h' := no_increase π he'
  funext i
  have hh := congrFun h' (π.symm i)
  rw [act_apply,Function.comp_apply,← hh,Function.comp_apply,Equiv.apply_symm_apply]

end Prism
end ANNS.ChapterIII.Triangulations
