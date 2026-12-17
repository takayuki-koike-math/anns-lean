module

public import ANNS.ChapterIII.RankJumpImage

/-! # ANNS III.2.13. Stalkwise image of multiplication by z via the special fiber -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

namespace RankJump

open ProductBundle

set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
open Modules Descent Descent.Frame Twist.LocalCoordinates TensorStalk

variable {U : Opens ℂ} {z : ℂ}

attribute [local instance] PointFiber.fiberModule

abbrev C := cokernel φ

theorem off_origin (hz : z ≠ 0) : Surjective (pointMap z φ) := by
  let V : Opens ℂ := ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩
  intro v
  obtain ⟨T,k,ht,a,rfl⟩ := rep (M := L.sheaf) (U := V) (x := z) hz v
  obtain ⟨b,hb⟩ := (divisible_iff a).mpr fun h ↦ False.elim (k h rfl)
  exact ⟨germ L.sheaf ht b, (pointMap_germ φ ht b).trans (congrArg (germ L.sheaf ht) hb)⟩

theorem at_origin (u : stalk L.sheaf (0 : ℂ)) :
    (∃ v, pointMap (0 : ℂ) φ v = u) ↔
      Presentation.residueZero Atlas.line.object (0 : ℂ) L.sheaf u := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨V,_,hv,a,rfl⟩ := rep (M := L.sheaf)
      (show (0 : ℂ) ∈ (⊤ : Opens ℂ) from trivial) v
    rw [pointMap_germ]
    apply (L.vanish_iff ⟨0,hv⟩ _).mp
    change L.predicate.ev (φ.val.app (Opposite.op V) a) ⟨0,hv⟩ = _
    rw [show L.predicate.ev (φ.val.app (Opposite.op V) a) ⟨0,hv⟩ = _ from
      L.map_apply L multiply_hol a ⟨0,hv⟩]
    simp [multiply]
  · obtain ⟨U,_,hu,a,rfl⟩ :=
      rep (M := L.sheaf) (show (0 : ℂ) ∈ (⊤ : Opens ℂ) from trivial) u
    intro h
    have hz := (L.vanish_iff ⟨0,hu⟩ a).mpr h
    obtain ⟨b,hb⟩ := (divisible_iff a).mpr fun k ↦
      (coeff_apply a ⟨0,k⟩).trans (congrFun hz 0)
    exact ⟨germ L.sheaf hu b,(pointMap_germ φ hu b).trans (congrArg (germ L.sheaf hu) hb)⟩


end RankJump

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
