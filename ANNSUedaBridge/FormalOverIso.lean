module

public import ANNSUedaBridge.FormalOverLinear

/-! # ANNS IV.6.15, arbitrary dimension. An isomorphism on a neighborhood from invertible local maps -/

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

variable (f : LocalMap M N P) (h : S ≤ iSup P)

theorem comp_eq (g : LocalMap N M P) (v : ∀ i {T : Opens B} (k : T ≤ P i) (a : sec M T),
    g.map i k (f.map i k a) = a) : hom f h ≫ hom g h = 𝟙 (M.over S) := by
  ext T a
  have r := T.unop.hom.le.trans h
  change app g r (app f r a) = a
  apply section_ext r
  intro i
  rw [formula g r _ i _ inf_le_right, formula f r _ i _ inf_le_right,v]

def iso (hf : f.Bijective) : M.over S ≅ N.over S where
  hom := hom f h
  inv := hom (f.inverse hf) h
  hom_inv_id := comp_eq f h _ (fun i _ k a ↦ (f.equiv hf i k).symm_apply_apply a)
  inv_hom_id := comp_eq (f.inverse hf) h _ (fun i _ k a ↦ (f.equiv hf i k).apply_symm_apply a)

end FormalPrinciple.OverMap
end
end ANNS.ChapterIV.JetTopology
