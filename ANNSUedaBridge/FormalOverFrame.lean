module

public import ANNSUedaBridge.FormalOverScale

/-! # ANNS IV.6.15, arbitrary dimension. A frame on the whole union from local units -/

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
namespace FormalPrinciple.Scale
universe u
variable {B : RingedSpace.{u}} {M : Modules.Mod B}
  {ι : Type u} {P : ι → Opens B} {D T S : Opens B}

variable {V : ι → Opens B} (e : ∀ i, Frame M (V i)) (d : ∀ i,P i ≤ V i)
  (u : ∀ i {T : Opens B}, T ≤ P i → (R B T)ˣ)
  (r : ∀ i {D T : Opens B} (h : T ≤ P i) (k : D ≤ T),
    resR k (u i h).val = (u i (k.trans h)).val)
  (c : ∀ i j {T : Opens B} (h : T ≤ P i) (k : T ≤ P j),
    coeff (e i) (e j) (h.trans (d i)) (k.trans (d j)) * (u j k).val = (u i h).val)

include r c in
theorem bijective : (maps e d u r c).Bijective := fun i _ h => (coord e d u i h).bijective

def frame (h : S ≤ iSup P) : Frame M S :=
  (OverMap.iso (maps e d u r c) h (bijective e d u r c)).symm

end FormalPrinciple.Scale
end
end ANNS.ChapterIV.JetTopology
