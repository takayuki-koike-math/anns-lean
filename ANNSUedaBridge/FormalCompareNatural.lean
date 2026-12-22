module

public import ANNSUedaBridge.FormalCompareCoordinates

/-! # ANNS IV.6.1–4 and IV.6.15. Change of coordinates in the source and target -/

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
namespace FormalPrinciple.Coordinates
universe u
variable {B : RingedSpace.{u}} {M N : Modules.Mod B}
  {ι : Type u} {P : ι → Opens B} {D T S : Opens B}

variable {U V : Opens B} (E : N.over S ≅ M.over S) (e : Frame M U) (f : Frame N V)

theorem change_frame {U' V' : Opens B} (e' : Frame M U') (f' : Frame N V')
    (t : T ≤ S) (h : T ≤ U) (k : T ≤ V) (h' : T ≤ U') (k' : T ≤ V') :
    coeff e e' h h' * value E e' f' t h' k' =
      value E e f t h k * coeff f f' k k' := by
  unfold value
  rw [← Framing.val_change e e' h h' (act E t (vec f' k' 1)),
    mul_comm (val e h (act E t (vec f k 1))),coeff,← smul_eq_mul,← map_smul,
    ← map_smul,← map_smul,smul_eq_mul,mul_one,vec_val]

end FormalPrinciple.Coordinates
end
end ANNS.ChapterIV.JetTopology
