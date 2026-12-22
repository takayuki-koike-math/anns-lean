module

public import ANNS.ChapterII.RingedInverseImage

/-! # ANNS IV.2.13. Characteristic sections of clopen subsets of an inverse image sheaf -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.SteinSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical

open TopCat.Presheaf
variable {X : TopCat.{0}} (F : X.Sheaf CommRingCat.{0})

abbrev globalRing := F.obj.obj (op ⊤)
abbrev read (x : X) := (germ (X:=X) (C:=CommRingCat.{0}) F.obj ⊤ x trivial).hom

theorem read_ext {a b : globalRing F} (h : ∀ x : X, read F x a = read F x b) : a = b :=
  section_ext F ⊤ a b (fun x _ => h x)

theorem characteristic_exists {S : Set X} (hs : IsClopen S) :
    ∃ e : globalRing F, ∀ x : X, read F x e = if x ∈ S then 1 else 0 := by
  let U : Bool → Opens X
    | true => ⟨S,hs.2⟩
    | false => ⟨Sᶜ,hs.1.isOpen_compl⟩
  let s : ∀ i, F.obj.obj (op (U i))
    | true => 1
    | false => 0
  have c : (⊤ : Opens X) ≤ iSup U := by
    intro x _
    rw [Opens.mem_iSup]
    by_cases h : x ∈ S
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  have h : IsCompatible F.obj U s := by
    intro i j
    by_cases e : i = j
    · subst i
      rfl
    apply section_ext F (U i ⊓ U j)
    intro x b
    cases i <;> cases j
    · exact (e rfl).elim
    · exact (b.1 b.2).elim
    · exact (b.2 b.1).elim
    · exact (e rfl).elim
  let i (j) : U j ⟶ ⊤ := homOfLE le_top
  obtain ⟨e,k,_⟩ := F.existsUnique_gluing' U ⊤ i c s h
  refine ⟨e,fun x => ?_⟩
  have v (j) (b : x ∈ U j) : read F x e = germ (X:=X) (C:=CommRingCat.{0}) F.obj (U j) x b (s j) :=
    (germ_res_apply (X:=X) (C:=CommRingCat.{0}) F.obj (i j) x b e).symm.trans
      (congrArg (germ (X:=X) (C:=CommRingCat.{0}) F.obj (U j) x b) (k j))
  split
  · next b => exact (v true b).trans (map_one (germ (X:=X) (C:=CommRingCat.{0}) F.obj (U true) x b).hom)
  · next b => exact (v false b).trans (map_zero (germ (X:=X) (C:=CommRingCat.{0}) F.obj (U false) x b).hom)

end
end ANNS.ChapterIV.SteinSequence
