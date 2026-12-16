module

public import ANNS.ChapterII.RingedTensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization

/-! # II.3.104–105. Local isomorphisms before module sheafification -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Modules
open SheafOfModules
universe u

variable {X : RingedSpace.{u}}

variable {ι : Type u} {P : ι → Opens X}

theorem local_iso {A B : pre X} (f : A ⟶ B) (hp : iSup P = ⊤)
    (hf : ∀ i (U : Opens X), U ≤ P i → Function.Bijective (f.app (op U))) :
    IsIso ((sheafify X).map f) := by
  have hw : (Opens.grothendieckTopology X).W
      ((PresheafOfModules.toPresheaf (ring X).obj).map f) := by
    rw [GrothendieckTopology.W_iff_isLocallyBijective]
    constructor
    · constructor
      intro V x y e p h
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show p ∈ iSup P by rw [hp]; trivial)
      let U := V.unop ⊓ P i
      let m : U ⟶ V.unop := homOfLE inf_le_left
      refine ⟨U,m,?_,h,hi⟩
      apply (hf i U inf_le_right).1
      exact (PresheafOfModules.naturality_apply f m.op x).trans
        ((congrArg (fun a ↦ B.map m.op a) e).trans
          (PresheafOfModules.naturality_apply f m.op y).symm)
    · constructor
      intro V x p h
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show p ∈ iSup P by rw [hp]; trivial)
      let U := V ⊓ P i
      let m : U ⟶ V := homOfLE inf_le_left
      exact ⟨U,m,(hf i U inf_le_right).2 (B.map m.op x),h,hi⟩
  have eq := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms.{u}
    (𝟙 (ring X).obj)
  exact (congrArg (fun W ↦ W f) eq).mp hw

end Modules
end ANNS.ChapterII.Ringed
