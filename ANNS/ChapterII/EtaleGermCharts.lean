module

public import ANNS.ChapterII.SheafificationStalkIso
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.IsLocalHomeomorph

/-! # ANNS II.3.57. Local charts of the space of germs -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology TopCat.Presheaf

namespace ANNS.ChapterII

universe u

namespace GermSpace

variable {X : TopCat.{u}} (F : X.Presheaf (Type u))

variable (U : Opens X) (s : F.obj (op U))

def graph : Set F.EtaleSpace :=
  {p | ∃ h : p.base ∈ U, p.germ = F.germ U p.base h s}

def graphMap (x : U) : F.EtaleSpace := ⟨x.val, F.germ U x x.property s⟩

theorem graph_open : IsOpen (graph F U s) :=
  isOpen_iff_mem_nhds.mpr (fun p ⟨h,hp⟩ ↦ p.eventually_nhds h s hp.symm)

theorem graph_continuous : Continuous (graphMap F U s) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨V,t,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,he⟩
  change x.val ∈ V at hx
  change F.germ U x.val x.property s = F.germ V x.val hx t at he
  obtain ⟨W,hw,i,j,hij⟩ := F.germ_eq (U := U) (V := V) x.val x.property hx s t he
  filter_upwards [continuous_subtypeVal.continuousAt (x := x) (W.isOpen.mem_nhds hw)] with y hy
  refine ⟨j.le hy, ?_⟩
  exact (F.germ_res_apply i y.val hy s).symm.trans
    ((congrArg (fun z ↦ F.germ W y.val hy z) hij).trans (F.germ_res_apply j y.val hy t))

open scoped Classical in
def chart (p : F.EtaleSpace) : OpenPartialHomeomorph F.EtaleSpace X where
  toFun := EtaleSpace.base
  invFun x := if h : x ∈ (U : Set X) then graphMap F U s ⟨x,h⟩ else p
  source := graph F U s
  target := U
  map_source' := fun _ h ↦ h.choose
  map_target' x h := by
    rw [dite_eq_left h]
    exact ⟨h,rfl⟩
  left_inv' := by
    rintro ⟨x,g⟩ ⟨hx,hg⟩
    dsimp at hg ⊢
    erw [dite_eq_left hx, hg]
    rfl
  right_inv' x hx := by rw [dite_eq_left hx]; rfl
  open_source := graph_open F U s
  open_target := U.isOpen
  continuousOn_toFun := (EtaleSpace.continuous_base F).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert graph_continuous F U s using 1
    funext x
    exact dite_eq_left x.property

theorem local_homeomorphism : IsLocalHomeomorph (EtaleSpace.base (F := F)) := by
  intro p
  obtain ⟨U,h,s,hs⟩ := F.exists_germ_eq p.germ
  exact ⟨chart F U s p, ⟨h,hs.symm⟩, rfl⟩

end GermSpace

end ANNS.ChapterII
