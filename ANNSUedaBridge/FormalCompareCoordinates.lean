module

public import ANNSUedaBridge.FormalOverCompare

/-! # ANNS IV.6.1–4 and IV.6.15. Units expressing an actual isomorphism on each overlap -/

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

def act (t : T ≤ S) : sec N T →ₗ[R B T] sec M T :=
  (E.hom.val.app (op (Over.mk (homOfLE t)))).hom

theorem natural (t : T ≤ S) (k : D ≤ T) (a : sec N T) :
    act E (k.trans t) (resM k a) = resM k (act E t a) :=
  PresheafOfModules.naturality_apply E.hom.val (Over.homMk
    (U := Over.mk (homOfLE (k.trans t))) (V := Over.mk (homOfLE t)) (homOfLE k)).op a

theorem inverse (t : T ≤ S) (a : sec M T) : act E t (act E.symm t a) = a :=
  congrArg (fun i : M.over S ⟶ M.over S ↦
    i.val.app (op (Over.mk (homOfLE t))) a) E.inv_hom_id

def value (t : T ≤ S) (h : T ≤ U) (k : T ≤ V) : R B T :=
  val e h (act E t (vec f k 1))

theorem res (t : T ≤ S) (h : T ≤ U) (k : T ≤ V) (l : D ≤ T) :
    resR l (value E e f t h k) = value E e f (l.trans t) (l.trans h) (l.trans k) := by
  rw [value,value,← val_res,← natural,← vec_res,map_one]

theorem cancels (t : T ≤ S) (h : T ≤ U) (k : T ≤ V) :
    value E e f t h k * value E.symm f e t k h = 1 := by
  unfold value
  rw [mul_comm,← smul_eq_mul,← map_smul,← map_smul,← map_smul,smul_eq_mul,mul_one,
    vec_val,inverse,val_vec]

end FormalPrinciple.Coordinates
end
end ANNS.ChapterIV.JetTopology
