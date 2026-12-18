module

public import ANNS.ChapterIII.DoubleEndomorphisms

/-! # ANNS III.2.35. The action is also the actual local homomorphism on every germ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

open LocalCoordinates

def stalkIso (p : point.space) : LocalRing point p ≃+* DualNumber ℂ :=
  (unique 1 p).symm ▸ (show LocalRing point (origin 1) ≃+* DualNumber ℂ from double)

theorem stalkIso_global (p : point.space) (s : functions) :
    stalkIso p (globalGerm point p s) = read s := by
  rw [unique 1 p]
  rfl

theorem stalk_action (f : point ⟶ point) (p : point.space)
    (z : LocalRing point (f.val.base p)) :
    stalkIso p (f.val.stalkMap p z) =
      ⟨(stalkIso (f.val.base p) z).fst,(stalkIso (f.val.base p) z).snd * slope f⟩ := by
  obtain ⟨s,hs⟩ := globalIso.surjective (stalkIso (f.val.base p) z)
  have h : globalGerm point (f.val.base p) s = z :=
    (stalkIso _).injective ((stalkIso_global _ _).trans hs)
  rw [← h]
  change stalkIso p (localMap f p _) = _
  rw [local_global,stalkIso_global,stalkIso_global,dual_action]

theorem scale_stalk (a : ℂ) (p : point.space)
    (z : LocalRing point ((scale a).val.base p)) :
    IsLocalHom (localMap (scale a) p) ∧
    stalkIso p ((scale a).val.stalkMap p z) =
      ⟨(stalkIso ((scale a).val.base p) z).fst,(stalkIso ((scale a).val.base p) z).snd * a⟩ := by
  refine ⟨(scale a).val.prop p,?_⟩
  rw [stalk_action,slope_scale]

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
