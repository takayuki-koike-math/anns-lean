module

public import ANNS.ChapterII.ReflectedColimits
public import ANNS.ChapterII.FreeFamilySections

/-! # ANNS II.3.103, Stacks 01C6. Epimorphisms over one open set are characterized by local lifts on its subopens. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Family

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


variable {A B : SheafOfModules.{u} (ringAt X U)}

theorem epi_iff_locallySurjective (g : A ⟶ B) :
    Epi g ↔ Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf (ringAt X U)).map g) := by
  have := SheafModules.module_colimits (ringAt X U)
  let _ : Abelian (Sheaf ((J X).over U) AddCommGrpCat.{u}) := by infer_instance
  rw [Sheaf.isLocallySurjective_iff_epi']
  exact ⟨fun _ ↦ CategoryTheory.Functor.map_epi _ _,
    fun h ↦ (SheafOfModules.toSheaf _).epi_of_epi_map h⟩

theorem epi_iff_lift (g : A ⟶ B) :
    Epi g ↔ ∀ (V : Over U) (a : B.val.obj (op V)) (x : X), x ∈ V.left →
      ∃ (D : Over U) (k : D ⟶ V), x ∈ D.left ∧
        ∃ b, g.val.app (op D) b = B.val.map k.op a := by
  rw [epi_iff_locallySurjective]
  constructor
  · intro h V a x hx
    have he := h.imageSieve_mem (U := V) a
    rw [GrothendieckTopology.mem_over_iff] at he
    obtain ⟨W,k,⟨D,m,n,⟨b,hb⟩,_⟩,hw⟩ := he x hx
    exact ⟨D,m,n.le hw,b,hb⟩
  · intro h
    constructor
    intro V a
    rw [GrothendieckTopology.mem_over_iff]
    intro x hx
    obtain ⟨D,k,hd,b,hb⟩ := h V a x hx
    exact ⟨D.left,k.left,⟨D,k,𝟙 _,⟨b,hb⟩,Subsingleton.elim _ _⟩,hd⟩

end ANNS.ChapterII.Ringed.FreeGerms.Family
