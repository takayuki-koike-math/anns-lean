module

public import ANNS.ChapterII.RingedIso

/-! # ANNS IV.6.15, arbitrary dimension. Descent on an arbitrary union of opens -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed Modules Descent Descent.Frame
namespace FormalPrinciple.OverMap
universe u
variable {B : RingedSpace.{u}} {M N : Modules.Mod B}
  {ι : Type u} {P : ι → Opens B} {D T S : Opens B}

theorem cover (h : T ≤ iSup P) : iSup (fun i => T ⊓ P i) = T := by
  apply le_antisymm (iSup_le (fun _ => inf_le_left))
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h hx)
  exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩

theorem section_ext (h : T ≤ iSup P) (a b : sec M T)
    (e : ∀ i, resM (inf_le_left : T ⊓ P i ≤ T) a = resM inf_le_left b) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf.{u} (ring B)).obj M)
    (fun i ↦ T ⊓ P i) T (fun _ ↦ homOfLE inf_le_left) (cover h).ge a b e

variable (f : LocalMap M N P)

theorem glue (h : T ≤ iSup P) (a : sec M T) : ∃ b : sec N T, ∀ i,
    resM (inf_le_left : T ⊓ P i ≤ T) b = f.patch a i :=
  (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf.{u} (ring B)).obj N)
    (fun i ↦ T ⊓ P i) T (fun _ ↦ homOfLE inf_le_left) (cover h).ge _ (f.compatible a)).exists

def app (h : T ≤ iSup P) (a : sec M T) : sec N T := (glue f h a).choose

theorem formula (h : T ≤ iSup P) (a : sec M T) (i : ι) (j : D ≤ T) (k : D ≤ P i) :
    resM j (app f h a) = f.map i k (resM j a) := by
  have e := congrArg (resM (le_inf j k)) ((glue f h a).choose_spec i)
  unfold LocalMap.patch at e
  rw [res_comp,f.natural,res_comp] at e
  exact e

end FormalPrinciple.OverMap
end
end ANNS.ChapterIV.JetTopology
