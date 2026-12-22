module

public import ANNSUedaBridge.FormalOverIso
public import ANNS.ChapterII.RingedClassification

/-! # ANNS IV.6.15, arbitrary dimension. Multiplication by a nowhere vanishing local section -/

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

def coord (i : ι) (h : T ≤ P i) : R B T ≃ₗ[R B T] sec M T :=
  (LinearEquiv.smulOfUnit (u i h)).trans (Framing.coord (e i) (h.trans (d i))).symm

theorem coord_apply (i : ι) (h : T ≤ P i) (a : R B T) :
    coord e d u i h a = vec (e i) (h.trans (d i)) ((u i h).val * a) := rfl

include r c in
def maps : LocalMap (SheafOfModules.unit (ring B)) M P where
  map i _ h := (coord e d u i h).toLinearMap
  natural := by
    intro i D T h k a
    change resM k (coord e d u i h a) = coord e d u i (k.trans h) (resR k a)
    rw [coord_apply,coord_apply,← vec_res,map_mul,r i h k]
  agree := by
    intro i j T h k a
    apply (Framing.coord (e i) (h.trans (d i))).injective
    change val (e i) _ (coord e d u i h a) = val (e i) _ (coord e d u j k a)
    rw [Framing.val_change (e i) (e j) (h.trans (d i)) (k.trans (d j)) (coord e d u j k a),
      coord_apply,coord_apply,val_vec,val_vec,← mul_assoc,c i j h k]

end FormalPrinciple.Scale
end
end ANNS.ChapterIV.JetTopology
