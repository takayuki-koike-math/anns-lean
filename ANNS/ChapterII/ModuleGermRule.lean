module

public import ANNS.ChapterII.ClosedGermExtension
public import ANNS.ChapterII.InjectiveFlabby

/-! # ANNS II.3.62–63. Locally represented sections of module stalks -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable (F : SheafOfModules.{u} R)

abbrev Family := ∀ x : X, stalkObj R x F
abbrev Sec (U : Opens X) := F.val.obj (op U)

def germAt {U : Opens X} (s : Sec R F U) (x : X) (hx : x ∈ U) : stalkObj R x F :=
  (TopCat.Presheaf.germ F.val.presheaf U x hx).hom s

open scoped Classical in
def family {U : Opens X} (s : Sec R F U) : Family R F :=
  fun x ↦ if h : x ∈ U then germAt R F s x h else 0

theorem family_eq {U : Opens X} (s : Sec R F U) (x : X) (hx : x ∈ U) :
    family R F s x = germAt R F s x hx := by simp [family,hx]

theorem germ_res {U V : Opens X} (i : V ⟶ U) (s : Sec R F U) (x : X) (hx : x ∈ V) :
    germAt R F (U := V) (F.val.map i.op s) x hx = germAt R F s x (i.le hx) :=
  TopCat.Presheaf.germ_res_apply F.val.presheaf i x hx s

theorem near_germ {U V : Opens X} (s : Sec R F U) (t : Sec R F V)
    (x : X) (hx : x ∈ U) (hy : x ∈ V) (he : germAt R F s x hx = germAt R F t x hy) :
    ∀ᶠ y in 𝓝 x, family R F s y = family R F t y := by
  obtain ⟨W,hw,i,j,h⟩ := TopCat.Presheaf.germ_eq F.val.presheaf x hx hy s t he
  filter_upwards [W.isOpen.mem_nhds hw] with y h'
  rw [family_eq R F s y (i.le h'),family_eq R F t y (j.le h')]
  exact (germ_res R F i s y h').symm.trans
    ((congrArg (fun z : Sec R F W ↦ germAt R F z y h') h).trans (germ_res R F j t y h'))

def rule : GermRule X (fun x ↦ stalkObj R x F) where
  valid x f := ∃ (U : Opens X) (_ : x ∈ U) (s : Sec R F U), ∀ᶠ y in 𝓝 x, family R F s y = f y
  congr := by
    rintro x f g ⟨U,hx,s,h⟩ he
    exact ⟨U,hx,s,(h.and he).mono fun _ he ↦ he.1.trans he.2⟩
  open_valid := by
    rintro x f ⟨U,hx,s,h⟩
    filter_upwards [U.isOpen.mem_nhds hx,eventually_eventually_nhds.mpr h] with y hy hy'
    exact ⟨U,hy,s,hy'⟩
  unique := by
    rintro x f g ⟨U,hx,s,h⟩ ⟨V,hy,t,k⟩ he
    have e := h.self_of_nhds.trans (he.trans k.self_of_nhds.symm)
    rw [family_eq R F s x hx,family_eq R F t x hy] at e
    filter_upwards [h,k,near_germ R F s t x hx hy e] with y hs ht he
    exact hs.symm.trans (he.trans ht)

theorem valid_family {U : Opens X} (s : Sec R F U) (x : X) (hx : x ∈ U) :
    (rule R F).valid x (family R F s) := ⟨U,hx,s,Filter.Eventually.of_forall fun _ ↦ rfl⟩

theorem sec_ext {U : Opens X} {s t : Sec R F U}
    (h : ∀ x ∈ U, family R F s x = family R F t x) : s = t := by
  apply TopCat.Presheaf.section_ext ((toTopSheaf R).obj F) U
  intro x hx
  exact (family_eq R F s x hx).symm.trans ((h x hx).trans (family_eq R F t x hx))

end SheafModules

end ANNS.ChapterII
