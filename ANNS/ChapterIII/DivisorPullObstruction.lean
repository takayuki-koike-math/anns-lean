module

public import ANNS.ChapterIII.EffectiveIdealPull
public import ANNS.ChapterIII.AxisDivisor
public import ANNS.ChapterIII.AxisIdeal

/-! # ANNS III.2.70. The obstruction to pulling back along the inclusion of the divisor, including a coordinate axis -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Pullback

variable {D E : Divisor R} {φ : T ⟶ R} {F G : Divisor T} {y : T.space} {Z : Opens T.space}

open Twist

theorem vanishes_at (J : DefiningIdeal R) (hv : J.Vanishes φ) (y : T.space)
    {a : LocalRing R (φ.val.base y)} (ha : a ∈ J.atPoint (φ.val.base y)) :
    sharp φ y a = 0 := by
  obtain ⟨U,hu,s,hs,rfl⟩ := (J.mem_atPoint a).mp ha
  apply (PresheafedSpace.stalkMap_germ_apply φ.val.toHom U y hu s).trans
  exact (congrArg (germAt T (show y ∈ pre φ U from hu)) (hv U s hs)).trans (map_zero _)

theorem cannot_pull_through (hD : Effective D) (hf : (ideal hD).Vanishes φ)
    (p : T.space) : ¬ CanPull φ D := by
  obtain ⟨U,hu,s,hs,hd⟩ := hD (φ.val.base p)
  apply cannot_pull_zero p hd hu
  apply vanishes_at _ hf
  rw [ideal_equation hD hs hd ⟨_,hu⟩]
  exact Ideal.subset_span rfl

theorem cannot_pull_inclusion (hD : Effective D) (p : (ideal hD).base) :
    ¬ CanPull (ideal hD).inclusionMap D :=
  cannot_pull_through hD (fun _ t ht ↦ ((ideal hD).kernel_iff t).mpr ht) p

open PlaneCusp

theorem axis_example (i : Fin 2) :
    ¬ CanPull (Node.B i).inclusionMap (principal plane ⊤ (liftUnit (axis_regular i))) := by
  let p : (Node.B i).base := ⟨(0 : H 2),by rw [Node.axis_support]; rfl⟩
  have hd : Defines (principal plane ⊤ (liftUnit (axis_regular i))) (liftUnit (axis_regular i)) := rfl
  apply cannot_pull_zero p hd trivial
  change (Node.B i).germRestrict p (Node.parameter p.val i) = 0
  rw [← RingHom.mem_ker,DefiningIdeal.germRestrict_ker,Node.axis_ideal]
  exact Ideal.subset_span rfl

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
