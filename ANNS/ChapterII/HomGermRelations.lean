module

public import ANNS.ChapterII.HomGermAction

/-! # ANNS II.3.103 and II.3.108. An equality of germ maps persists near a point when the common source is finite locally free. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.HomGerm

open Modules Descent Descent.Frame Twist.LocalCoordinates TensorStalk
open InternalHom (homSheaf atOpen compose ofHom)
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V D T : Opens X} {M N P : Modules.Mod X} {x : X}


theorem equal_near (h : FiniteLocallyFree M) {a b : sec (homSheaf M N) U}
    (hx : x ∈ U) (he : value a hx = value b hx) :
    ∃ (D : Opens X) (k : D ≤ U), x ∈ D ∧ resM k a = resM k b := by
  have hg := (StalkHom.bijective N h x).1 he
  obtain ⟨D,hd,k,l,hl⟩ := equal_after hx hx a b hg
  exact ⟨D,k,hd,hl⟩

theorem persists (h : FiniteLocallyFree M) {a b : sec (homSheaf M N) U}
    (hx : x ∈ U) (he : value a hx = value b hx) :
    ∃ (D : Opens X) (k : D ≤ U), x ∈ D ∧
      ∀ (y : X) (hy : y ∈ D), value a (k hy) = value b (k hy) := by
  obtain ⟨D,k,hd,hk⟩ := equal_near h hx he
  exact ⟨D,k,hd,fun y hy ↦ (value_res a k hy).symm.trans (hk ▸ value_res b k hy)⟩

theorem identity_near (h : FiniteLocallyFree M) (a : sec (homSheaf M N) U)
    (b : sec (homSheaf N M) U) (hx : x ∈ U)
    (he : Function.LeftInverse (value b hx) (value a hx)) :
    ∃ (D : Opens X) (k : D ≤ U), x ∈ D ∧ ∀ (y : X) (hy : y ∈ D),
      Function.LeftInverse (value b (k hy)) (value a (k hy)) := by
  have eq : value (M := M) (N := M) (compose a b) hx = value (ofHom (𝟙 M) U) hx := by
    rw [comp,identity]
    exact LinearMap.ext he
  obtain ⟨D,k,hd,hk⟩ := persists h hx eq
  refine ⟨D,k,hd,fun y hy ↦ ?_⟩
  have hl := hk y hy
  rw [comp,identity] at hl
  exact LinearMap.congr_fun hl

end ANNS.ChapterII.Ringed.HomGerm
