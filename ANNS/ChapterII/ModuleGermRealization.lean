module

public import ANNS.ChapterII.ModuleGermRule

/-! # ANNS II.3.62(ii). Realizing families on opens and neighborhoods of closed sets -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable (F : SheafOfModules.{u} R) {U : Opens X} (f : Family R F)

theorem local_section (x : X) (hx : x ∈ U) (h : (rule R F).valid x f) :
    ∃ (V : Opens X) (_ : x ∈ V) (_ : V ≤ U) (s : Sec R F V),
      ∀ y ∈ V, family R F s y = f y := by
  obtain ⟨W,hw,s,hs⟩ := h
  obtain ⟨D,hd,ho,hx'⟩ := mem_nhds_iff.mp
    (hs.and (Filter.Eventually.and (p := fun y ↦ y ∈ U) (q := fun y ↦ y ∈ W)
      (U.isOpen.mem_nhds hx) (W.isOpen.mem_nhds hw)))
  let V : Opens X := ⟨D,ho⟩
  let i : V ⟶ W := homOfLE (fun _ hy ↦ (hd hy).2.2)
  let t : Sec R F V := F.val.map i.op s
  refine ⟨V,hx',fun _ hy ↦ (hd hy).2.1,t,fun y hy ↦ ?_⟩
  rw [family_eq R F t y hy]
  exact (germ_res R F i s y hy).trans
    ((family_eq R F s y (i.le hy)).symm.trans (hd hy).1)

theorem realize (h : ∀ x ∈ U, (rule R F).valid x f) :
    ∃ s : Sec R F U, ∀ x ∈ U, family R F s x = f x := by
  choose V hv hin t ht using fun x : U ↦ local_section R F f x.val x.property (h _ x.property)
  let G := (toTopSheaf R).obj F
  have cov : U ≤ iSup V := fun x hx ↦ (le_iSup V ⟨x,hx⟩ : V ⟨x,hx⟩ ≤ iSup V) (hv _)
  have hc : TopCat.Presheaf.IsCompatible G.obj V t := by
    intro i j
    apply TopCat.Presheaf.section_ext G (V i ⊓ V j)
    intro y hy
    exact (germ_res R F ((V i).infLELeft (V j)) (t i) y hy).trans
      (((family_eq R F (t i) y hy.1).symm.trans (ht i y hy.1)).trans
        (((germ_res R F ((V i).infLERight (V j)) (t j) y hy).trans
          ((family_eq R F (t j) y hy.2).symm.trans (ht j y hy.2))).symm))
  obtain ⟨s,hs,_⟩ := G.existsUnique_gluing' V U (fun i ↦ homOfLE (hin i)) cov t hc
  refine ⟨s,fun x hx ↦ ?_⟩
  let i : U := ⟨x,hx⟩
  rw [family_eq R F s x hx]
  exact (germ_res R F (homOfLE (hin i)) s x (hv i)).symm.trans
    ((congrArg (fun r : Sec R F (V i) ↦ germAt R F r x (hv i)) (hs i)).trans
      ((family_eq R F (t i) x (hv i)).symm.trans (ht i x (hv i))))

def validOpen : Opens X :=
  ⟨{x | (rule R F).valid x f}, isOpen_iff_mem_nhds.mpr (fun _ hx ↦ (rule R F).open_valid hx)⟩

theorem closed_realize [ParacompactSpace X] [T2Space X] {K : Set X}
    (hk : IsClosed K) (hf : (rule R F).Along K f) :
    ∃ (V : Opens X) (_ : K ⊆ V) (s : Sec R F V), ∀ x ∈ K, family R F s x = f x := by
  obtain ⟨t,ht,he⟩ := hf.extend hk
  let V := validOpen R F t
  obtain ⟨s,hs⟩ := realize R F t (U := V) (fun _ h ↦ h)
  exact ⟨V,fun x hx ↦ ht x hx,s,fun x hx ↦ (hs x (ht x hx)).trans (he x hx)⟩

end SheafModules

end ANNS.ChapterII
