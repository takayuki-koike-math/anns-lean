module

public import ANNS.ChapterII.CechSectionData

/-! # ANNS II.3.118. Extend the given section uniformities without altering any of them. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.OnOpens

open Topology
open scoped Classical
universe u
variable {X : TopCat.{u}} {ι κ : Type u} {Z : Set X} {F : AbSheaf X} {L : Opens X → Prop}
variable (p : OnOpens F L) {D E : Opens X}


theorem test {Y : Type*} [TopologicalSpace Y] (f : Y → S F.obj D) :
    @Continuous Y _ _ (p.initial D).toTopologicalSpace f ↔
    ∀ U (d : L U) (i : U ≤ D),
      @Continuous Y _ _ (p.unif U d).toTopologicalSpace (res F.obj i ∘ f) := by
  let : ∀ U : Parts L D, UniformSpace (S F.obj U.val) := fun U ↦ p.unif _ U.property.1
  rw [initial,UniformSpace.toTopologicalSpace_comap,continuous_induced_rng]
  constructor
  · intro h U d i
    exact (continuous_apply (show Parts L D from ⟨U,d,i⟩)).comp h
  · intro h
    exact continuous_pi (fun U : Parts L D ↦ h U.val U.property.1 U.property.2)

theorem projection (d : L D) (i : D ≤ E) :
    @Continuous _ _ (p.initial E).toTopologicalSpace (p.unif D d).toTopologicalSpace (res F.obj i) := by
  let := p.initial E
  exact (p.test (D := E) id).mp continuous_id D d i

theorem restriction (i : D ≤ E) :
    @Continuous _ _ (p.initial E).toTopologicalSpace (p.initial D).toTopologicalSpace (res F.obj i) := by
  let := p.initial E
  apply (p.test (res F.obj i)).mpr
  intro U d j
  have he : (res F.obj j) ∘ res F.obj i = res F.obj (j.trans i) := funext (res_res _ j i)
  rw [he]
  exact p.projection d (j.trans i)

theorem initial_eq (d : L D) : p.initial D = p.unif D d := by
  have e : (p.initial D).toTopologicalSpace = (p.unif D d).toTopologicalSpace := by
    apply le_antisymm
    · have he : ⇑(res F.obj (le_refl D)) = id := funext (res_id _)
      have h := p.projection d le_rfl
      rw [he] at h
      exact continuous_id_iff_le.mp h
    · let := p.unif D d
      exact continuous_id_iff_le.mp ((p.test (D := D) id).mpr fun U a i ↦ p.cont a d i)
  exact IsUniformAddGroup.ext (p.initial_group D) (p.group D d)
    (congrArg (fun t : TopologicalSpace (S F.obj D) ↦ @nhds _ t 0) e)

@[instance_reducible]
def extend (v : Scalars F) : SectionSpaces F where
  modC := v.modC
  smul := v.smul
  unif := p.initial
  group := p.initial_group
  cont := p.restriction

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.OnOpens
