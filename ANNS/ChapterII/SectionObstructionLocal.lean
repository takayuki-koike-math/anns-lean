module

public import ANNS.ChapterII.SectionObstructionRefine
public import ANNS.ChapterII.CechRefinementInjective

/-! # ANNS II.3.61, II.3.80, II.3.108. Describe the sign and every edge of the obstruction cocycle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Obstruction

universe u
open OrderedCech OrderedCech.Comparison Underlying
attribute [local instance] has_ext enough ANNS.ChapterII.sections_additive
variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {L M N : SheafOfModules.{u} R} {C T : ShortComplex (SheafOfModules.{u} R)}
    (h : C.ShortExact) {ι : Type u} {U : ι → Opens X}

variable {s : Γ C.X₃} {κ : Type u} {V : κ → Opens X}

abbrev sectionAt (M : SheafOfModules.{u} R) (V : Opens X) := M.val.obj (op V)

def along {D : Opens X} (i : ι) (k : D ≤ U i) (b : cochains M U 0) : sectionAt M D :=
  point (ab M).obj U b i k

def overlap {D : Opens X} (i j : ι) (k : D ≤ U i) (l : D ≤ U j) (a : cochains M U 1) :
    sectionAt M D := edge (ab M).obj U a i j k l

theorem along_map (u : M ⟶ N) {D : Opens X} (i : ι) (k : D ≤ U i) (b : cochains M U 0) :
    u.val.app (op D) (along i k b) = along i k (cm U ((forgetAb R).map u) 0 b) :=
  PresheafOfModules.naturality_apply u.val (homOfLE
    (show D ≤ meet U (fun _ : Fin 1 ↦ i) from fun _ h _ ↦ k h)).op _

theorem overlap_map (u : M ⟶ N) {D : Opens X} (i j : ι) (k : D ≤ U i) (l : D ≤ U j)
    (a : cochains M U 1) :
    u.val.app (op D) (overlap i j k l a) =
      overlap i j k l (cm U ((forgetAb R).map u) 1 a) := by
  have h : D ≤ meet U ![i,j] := by
    intro x hx t
    fin_cases t
    · exact k hx
    · exact l hx
  exact PresheafOfModules.naturality_apply u.val (homOfLE h).op (a ![i,j])

namespace Representative
variable (r : Representative C s U) {D : Opens X}

theorem lift_apply (i : ι) (k : D ≤ U i) :
    C.g.val.app (op D) (along i k r.lift) =
      C.X₃.val.map (homOfLE (le_top : D ≤ ⊤)).op s := by
  rw [along_map,r.lifts]
  exact res_res (ab C.X₃).obj (show D ≤ meet U (fun _ : Fin 1 ↦ i) from fun _ h _ ↦ k h)
    le_top s

theorem gap_apply (i j : ι) (k : D ≤ U i) (l : D ≤ U j) :
    C.f.val.app (op D) (overlap i j k l r.gap) =
      along j l r.lift - along i k r.lift := by
  rw [overlap_map,r.equation]
  exact delta_zero (ab C.X₂).obj U r.lift i j k l

end Representative

end ANNS.ChapterII.SheafModules.Obstruction
