module

public import ANNS.ChapterII.PullbackHomCoordinates

/-! # ANNS II.3.99, II.3.103–108. Internal Hom out of a finite locally free object commutes with arbitrary pullback. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackHom

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk PullbackStalk
open TensorHom InternalHom PullbackTensor
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N P Q : Modules.Mod Y} {U V W T : Opens Y} {x : X}


variable (h : FiniteLocallyFree M) (N : Modules.Mod Y)

include h in
theorem point_bijective (x : X) :
    Function.Bijective (pointMap x (comparison f M N)) := by
  obtain ⟨U,hx,I,hI,⟨e⟩⟩ := InternalHom.framed h (atBase f x)
  let := Fintype.ofFinite I
  let b := StalkHom.germBasis e hx
  let L := read (FramePullback.finite f h) ((inverse f).obj N) (extended f x b)
  have eq : (pointMap x (comparison f M N)) =
      ((columns f x h N b).trans L.symm).toLinearMap := by
    apply LinearMap.ext
    intro v
    apply L.injective
    exact (LinearMap.congr_fun (on_columns f x h N b) v).trans (L.apply_symm_apply _).symm
  rw [eq]
  exact ((columns f x h N b).trans L.symm).bijective

include h in
theorem comparison_isIso : IsIso (comparison f M N) := by
  have := (TensorStalk.mono_iff (comparison f M N)).mpr
    (fun x ↦ (point_bijective f h N x).1)
  have := (TensorStalk.epi_iff (comparison f M N)).mpr
    (fun x ↦ (point_bijective f h N x).2)
  exact isIso_of_mono_of_epi _

def iso :
    (inverse f).obj (homSheaf M N) ≅ homSheaf ((inverse f).obj M) ((inverse f).obj N) :=
  letI := comparison_isIso f h N
  asIso (comparison f M N)

end ANNS.ChapterII.Ringed.PullbackHom
