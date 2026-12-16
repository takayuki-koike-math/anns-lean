module

public import ANNS.ChapterII.FineSoft

/-! # ANNS II.3.63(iv). Separating closed sets by sections of a soft ring sheaf -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

abbrev Regular := SheafOfModules.unit R

def scalarGerm (x : X) (a : R.obj.obj (op ⊤)) : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) R.obj x :=
  (TopCat.Presheaf.germ R.obj ⊤ x trivial).hom a

theorem regular_eq (x : X) (a b : R.obj.obj (op ⊤))
    (h : family R (Regular R) (U := ⊤) a x = family R (Regular R) (U := ⊤) b x) :
    scalarGerm R x a = scalarGerm R x b := by
  rw [family_eq R _ _ x trivial,family_eq R _ _ x trivial] at h
  obtain ⟨V,hv,i,j,he⟩ := TopCat.Presheaf.germ_eq (Regular R).val.presheaf
    x (U := ⊤) (V := ⊤) trivial trivial a b h
  exact TopCat.Presheaf.germ_ext R.obj V hv i j he

theorem ring_cutoff [NormalSpace X] (h : IsSoft R (Regular R)) {K : Set X} (hk : IsClosed K)
    (U : Opens X) (hu : K ⊆ U) :
    ∃ a : R.obj.obj (op ⊤), (∀ x ∈ K, scalarGerm R x a = 1) ∧
      ∀ x ∉ U, ∀ᶠ y in 𝓝 x, scalarGerm R y a = 0 := by
  classical
  obtain ⟨W,ho,hw,hc⟩ := normal_exists_closure_subset hk U.isOpen hu
  let F := Regular R
  let f : Family R F := family R F (U := ⊤) (1 : R.obj.obj (op ⊤))
  let g : Family R F := family R F (U := ⊤) (0 : R.obj.obj (op ⊤))
  let t : Family R F := fun x ↦ if x ∈ W then f x else g x
  let L := K ∪ (U : Set X)ᶜ
  have hL : IsClosed L := hk.union U.isOpen.isClosed_compl
  have hv (x : X) (hx : x ∈ L) : (rule R F).valid x t := by
    rcases hx with hx|hx
    · apply (rule R F).congr (valid_family R F (U := ⊤) (1 : R.obj.obj (op ⊤)) x trivial)
      filter_upwards [ho.mem_nhds (hw hx)] with y hy
      exact (ite_eq_left hy).symm
    · have hn : x ∈ (closure W)ᶜ := fun h ↦ hx (hc h)
      apply (rule R F).congr (valid_family R F (U := ⊤) (0 : R.obj.obj (op ⊤)) x trivial)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      exact (ite_eq_right (show y ∉ W from fun h ↦ hy (subset_closure h))).symm
  let V := validOpen R F t
  obtain ⟨s,hs⟩ := realize R F t (U := V) (fun _ hx ↦ hx)
  obtain ⟨a,ha⟩ := (soft_iff_germs R F).mp h L hL V (fun x hx ↦ hv x hx) s
  have he (x : X) (hx : x ∈ L) : family R F a x = t x := (ha x hx).trans (hs x (hv x hx))
  refine ⟨a,?_,?_⟩
  · intro x hx
    have e : family R F a x = f x := (he x (.inl hx)).trans (ite_eq_left (hw hx))
    exact (regular_eq R x a 1 e).trans (map_one (TopCat.Presheaf.germ R.obj ⊤ x trivial).hom)
  · intro x hx
    have hn : x ∉ W := fun hm ↦ hx (hc (subset_closure hm))
    have e : family R F a x = g x := (he x (.inr hx)).trans (ite_eq_right hn)
    have en := (rule R F).unique (valid_family R F a x trivial)
      (valid_family R F (U := ⊤) (0 : R.obj.obj (op ⊤)) x trivial) e
    filter_upwards [en] with y hy
    exact (regular_eq R y a 0 hy).trans (map_zero (TopCat.Presheaf.germ R.obj ⊤ y trivial).hom)

end SheafModules

end ANNS.ChapterII
