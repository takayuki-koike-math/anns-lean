module

public import ANNS.ChapterII.PullbackHomPairing

/-! # ANNS II.3.99, II.3.103–108. Extensionality by germs and generators for arbitrary pullbacks. -/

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


open StalkHom

theorem local_ext {t u : sec (homSheaf M N) U}
    (h : ∀ (y : Y) (hy : y ∈ U), action M N y (germ _ hy t) = action M N y (germ _ hy u)) :
    t = u := by
  apply InternalHom.ext
  intro D k a
  apply TopCat.Presheaf.section_ext ((ANNS.ChapterII.SheafModules.toTopSheaf (ring Y)).obj N) D
  intro y hy
  have he := LinearMap.congr_fun (h y (k hy)) (germ M hy a)
  rw [← germ_res k t hy,← germ_res k u hy,action_germ,action_germ] at he
  exact he

theorem inverse_ext {L : Modules.Mod X}
    {t u : sec (homSheaf ((inverse f).obj M) L) (preimage f U)}
    (h : ∀ (D : Opens Y) (k : D ≤ U) (a : sec M D),
      atOpen t (FramePullback.le f k) (pullSection f M D a) =
        atOpen u (FramePullback.le f k) (pullSection f M D a)) :
    t = u := by
  apply local_ext
  intro x hx
  apply scalar_ext f x
  intro z
  obtain ⟨D,k,hd,a,rfl⟩ := rep (show atBase f x ∈ U from hx) z
  have ht : x ∈ preimage f D := hd
  rw [one_germ,← germ_res (FramePullback.le f k) t ht,
    ← germ_res (FramePullback.le f k) u ht,action_germ,action_germ]
  exact congrArg (germ L ht) (h D k a)

theorem comparison_open (k : V ≤ U) (t : sec (homSheaf M N) U) (a : sec M V) :
    atOpen ((comparison f M N).val.app (op (preimage f U))
      (pullSection f _ U t)) (FramePullback.le f k) (pullSection f M V a) =
        pullSection f N V (atOpen t k a) := by
  have he := PresheafOfModules.naturality_apply (comparison f M N).val
    (homOfLE (FramePullback.le f k)).op (pullSection f _ U t)
  refine Eq.trans (congrArg (fun u ↦ TensorHom.applyMap _ _ (preimage f V) u
    (pullSection f M V a)) he.symm) ?_
  rw [show ((inverse f).obj (homSheaf M N)).val.map (homOfLE (FramePullback.le f k)).op
      (pullSection f _ U t) = pullSection f _ V (resM k t) from (pullSection_res f _ k t).symm]
  exact comparison_eval f (resM k t) a

end ANNS.ChapterII.Ringed.PullbackHom
