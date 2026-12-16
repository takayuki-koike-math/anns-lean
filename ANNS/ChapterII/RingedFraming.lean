module

public import ANNS.ChapterII.RingedFrame
public import Mathlib.CategoryTheory.Sites.Spaces

/-! # II.3.103. Equivalence of local bases of rank one and frames -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}

structure Framing (M : Modules.Mod X) where
  I : Type u
  family : I → Opens X
  total : iSup family = ⊤
  frame : ∀ i, Frame M (family i)

namespace Framing
open SheafOfModules

def oneIso (X : RingedSpace.{u}) (U : Opens X) (I : Type u) (e : I ≃ Fin 1) :
    free I ≅ unit ((ring X).over U) where
  hom := Sigma.desc (fun _ ↦ 𝟙 _)
  inv := ιFree (e.symm 0)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc,Sigma.ι_comp_desc, Category.id_comp]
    change ιFree (R := (ring X).over U) (e.symm 0) = ιFree i ≫ 𝟙 _
    rw [Category.comp_id]
    exact congrArg (fun k ↦ ιFree k) (e.injective (Subsingleton.elim _ _))
  inv_hom_id := Sigma.ι_comp_desc _ _

theorem frames_iff : Nonempty (Framing M) ↔ Modules.Invertible M := by
  constructor
  · rintro ⟨D⟩
    let I := ULift.{u} (Fin 1)
    let ψ (i : D.I) := oneIso X (D.family i) I Equiv.ulift ≪≫ (D.frame i).symm
    let q : LocalGeneratorsData.{u} M := {
      I := D.I
      X := D.family
      coversTop := (Opens.coversTop_iff _ _).mpr D.total
      generators i := (free.generatingSections I).ofEpi (ψ i).hom }
    refine ⟨q,?_,fun _ ↦ ⟨Equiv.ulift⟩⟩
    constructor
    intro i
    dsimp only [q]
    rw [GeneratingSections.ofEpi_π]
    infer_instance
  · rintro ⟨q,hq,e⟩
    exact ⟨⟨q.I,q.X,(Opens.coversTop_iff _ _).mp q.coversTop,fun i ↦
      localBasis q i ≪≫ oneIso X (q.X i) (q.generators i).I (e i).some⟩⟩

end Framing
end Descent
end ANNS.ChapterII.Ringed
