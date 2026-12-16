module

public import ANNS.ChapterII.CompactOpenSupports

/-! # ANNS II.3.74. Splitting a compactly supported section of a flabby sheaf -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactMV

open MayerVietoris HomologicalComplex

variable [T2Space X] {U V W : Opens X}

variable [LocallyCompactSpace X] (F : SheafOfModules.{u} R)

theorem split_flabby (h : U ⊔ V = ⊤) (hf : IsFlabby R F) (s : CS R F ⊤) :
    ∃ u : CS R F U, ∃ v : CS R F V, u.val - v.val = s.val := by
  classical
  let K := supp R s.val
  have hk : IsCompact K := s.property.1
  have hd : K \ (V : Set X) ⊆ U := by
    intro x hx
    have hu : x ∈ U ⊔ V := by rw [h]; trivial
    exact Or.resolve_right hu hx.2
  obtain ⟨L,hl,h₁,h₂⟩ := exists_compact_between (hk.diff V.isOpen) U.isOpen hd
  let W : Opens X := ⟨interior L ∪ Lᶜ ∪ Kᶜ,
    (isOpen_interior.union hl.isClosed.isOpen_compl).union hk.isClosed.isOpen_compl⟩
  let a : Family R F := fun x ↦ if x ∈ interior L then family R F s.val x else 0
  have hv (x : X) (hx : x ∈ W) : (rule R F).valid x a := by
    rcases hx with (hx | hx) | hx
    · apply (rule R F).congr (valid_family R F s.val x trivial)
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy using (ite_eq_left hy).symm
    · apply (rule R F).congr (valid_zero R F x)
      filter_upwards [hl.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (ite_eq_right (show y ∉ interior L from fun k ↦ hy (interior_subset k))).symm
    · apply (rule R F).congr (valid_zero R F x)
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have he : family R F s.val y = 0 := not_not.mp hy
      simp [a,he]
  obtain ⟨w,hw⟩ := realize R F a hv
  obtain ⟨t,ht⟩ := (isFlabby_iff_restrictions_surjective R F).mp hf ⊤ W le_top w
  have he (x : X) (hx : x ∈ W) : family R F t x = a x :=
    (res_germ R F le_top t hx).symm.trans
      ((congrArg (fun z : Sec R F W ↦ family R F z x) ht).trans (hw x hx))
  have tk : supp R t ⊆ K := by
    intro x hx
    by_contra hn
    apply hx
    have hz : family R F s.val x = 0 := not_not.mp hn
    rw [he x (Or.inr hn)]
    simp [a,hz]
  have tu : supp R t ⊆ U := by
    intro x hx
    apply h₂
    by_contra hn
    apply hx
    rw [he x (Or.inl (Or.inr hn))]
    exact ite_eq_right (fun k ↦ hn (interior_subset k))
  have vk : supp R (t-s.val) ⊆ K :=
    (supp_sub R _ _).trans (Set.union_subset tk (Set.Subset.refl _))
  have vv : supp R (t-s.val) ⊆ V := by
    intro x hx
    by_contra hn
    have hi := h₁ ⟨vk hx,hn⟩
    apply hx
    have heq : family R F (t-s.val) x = family R F t x - family R F s.val x := by
      rw [family_eq R F _ x trivial,family_eq R F t x trivial,family_eq R F s.val x trivial]
      exact map_sub (TopCat.Presheaf.germ F.val.presheaf ⊤ x trivial).hom _ _
    rw [heq,he x (Or.inl (Or.inl hi))]
    simp [a,hi]
  exact ⟨⟨t,hk.of_isClosed_subset (supp_closed R _) tk,tu⟩,
    ⟨t-s.val,hk.of_isClosed_subset (supp_closed R _) vk,vv⟩,sub_sub_cancel _ _⟩

end CompactMV

end SheafModules

end ANNS.ChapterII
