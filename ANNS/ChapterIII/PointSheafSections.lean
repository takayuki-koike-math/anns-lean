module

public import ANNS.ChapterIII.LineEulerJump
public import ANNS.ChapterIII.KodairaPatch
public import ANNS.ChapterII.FlabbyModuleSheaves

/-! # ANNS III.2, (197). Sections of a sheaf concentrated at a closed point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Descent.Frame (sec resR resM)
open KodairaEmbedding
variable {M N : Mod R} {U V W : Opens R.space} {x : R.space}

def AtPoint (M : Mod R) (x : R.space) : Prop :=
  ∀ {U : Opens R.space},x ∉ U → ∀ s : sec M U,s = 0

theorem local_lift (f : M ⟶ N) [Epi f] (s : sec N U) (hx : x ∈ U) :
    ∃ (W : Opens R.space) (i : W ≤ U),x ∈ W ∧ ∃ t : sec M W,
      f.val.app (op W) t = resM i s := by
  have he := (TopCat.Sheaf.isLocallySurjective_iff_epi
    ((SheafModules.toTopSheaf (structureSheaf R)).map f)).mpr inferInstance
  obtain ⟨W,i,⟨t,ht⟩,hw⟩ := he.imageSieve_mem s x hx
  exact ⟨W,i.le,hw,t,ht⟩

theorem local_zero (s : sec M U)
    (h : ∀ y ∈ U, ∃ (V : Opens R.space) (i : V ≤ U),y ∈ V ∧ resM i s = 0) :
    s = 0 := by
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf.{0} _).obj M) U
  intro y hy
  obtain ⟨V,i,hv,he⟩ := h y hy
  rw [map_zero,← TopCat.Presheaf.germ_res_apply _ (homOfLE i) y hv]
  change TopCat.Presheaf.germ (X:=R.space.toTopCat) (C:=AddCommGrpCat.{0}) M.val.presheaf V y hv (resM i s) = _
  rw [he,map_zero]

namespace AtPoint
variable (h : AtPoint M x) [T1Space R.space]

def away (x : R.space) : Opens R.space := ⟨{x}ᶜ,isClosed_singleton.isOpen_compl⟩

include h in
theorem inj (i : V ≤ U) (hx : x ∈ V) : Function.Injective (resM (M:=M) i) := by
  intro s t he
  apply sub_eq_zero.mp
  apply local_zero
  intro y hy
  by_cases e : y = x
  · subst y
    refine ⟨V,i,hx,?_⟩
    exact (map_sub (M.val.map (homOfLE i).op).hom s t).trans (sub_eq_zero.mpr he)
  refine ⟨U ⊓ away x,inf_le_left,⟨hy,e⟩,?_⟩
  exact h (U:=U ⊓ away x) (fun hx' => hx'.2 rfl) _

include h in
theorem extend (hx : x ∈ V) (s : sec M V) : ∃ t : sec M ⊤,resM le_top t = s := by
  let F : Bool → Opens R.space := fun b => if b then V else away x
  let a : ∀ b,sec M (F b)
    | true => s
    | false => 0
  have cover : ⊤ ≤ iSup F := by
    intro y _
    by_cases e : y = x
    · subst y
      exact Opens.mem_iSup.mpr ⟨true,hx⟩
    exact Opens.mem_iSup.mpr ⟨false,e⟩
  have hc : TopCat.Presheaf.IsCompatible M.val.presheaf F a := by
    intro i j
    by_cases e : i = j
    · subst j
      rfl
    have ho : x ∉ F i ⊓ F j := by
      intro k
      cases i <;> cases j
      · exact e rfl
      · exact k.1 rfl
      · exact k.2 rfl
      · exact e rfl
    exact (h ho _).trans (h ho _).symm
  obtain ⟨t,ht⟩ := (TopCat.Sheaf.existsUnique_gluing'
    ((SheafOfModules.toSheaf.{0} _).obj M) F ⊤ (fun _ => homOfLE le_top) cover _ hc).exists
  exact ⟨t,ht true⟩

include h in
theorem flabby : IsFlabby (structureSheaf R) M := by
  apply (isFlabby_iff_restrictions_surjective _ _).mpr
  intro U V i s
  by_cases hv : x ∈ V
  · obtain ⟨t,ht⟩ := h.extend hv s
    exact ⟨resM le_top t,(res_comp i le_top t).trans ht⟩
  exact ⟨0,(map_zero _).trans (h hv s).symm⟩

end AtPoint

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex