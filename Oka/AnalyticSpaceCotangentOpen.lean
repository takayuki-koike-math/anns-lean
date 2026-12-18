module

public import Oka.AnalyticSpaceCotangent
public import Oka.AnalyticSpaceUnramifiedCriterion
public import Oka.AnalyticSpaceOpenRestriction

/-! The intrinsic dimension is preserved by open immersions. The open part of an open part is canonically isomorphic to a single open part. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

open IsLocalRing

theorem OpenImmersion.dimension {f : X ⟶ Y} (h : OpenImmersion f) (x : X) :
    embeddingDimension x = embeddingDimension (f.base x) := by
  have t := map_maximal (unramified_of_onto (f := f) (x := x) ((h.stalk x).surjective))
  let u := RingEquiv.ofBijective (f.stalkMap x) (h.stalk x)
  unfold embeddingDimension
  rw [← t]
  exact Ideal.spanFinrank_map_eq_of_ringEquiv u _

namespace OpenPart
variable (U : Opens X) (V : Opens U)

theorem dimension (p : U) :
    embeddingDimension (X := space U) p = embeddingDimension (X := X) p.val :=
  (immersion U).dimension p

theorem iterated :
    ∃ j : space (Open.up U V) ⟶ space (X := space U) V, IsIso j ∧
      j ≫ inclusion (X := space U) V = OpenPart.restrict (Open.up_le U) := by
  let W := Open.up U V
  let i := OpenPart.restrict (show W ≤ U from Open.up_le U)
  have v (q : W) : i.base q ∈ V := by
    rw [show i.base q = (⟨q.val,Open.up_le U q.property⟩ : U) from restrict_base _ q]
    exact (Open.up_mem U _).mp q.property
  let j := lift (X := space U) V i v
  have e : j ≫ inclusion (X := space U) V = i := lift_comp _ _ _
  refine ⟨j,?_,e⟩
  have l : OpenImmersion j := (immersion (X := space U) V).of_comp (e.symm ▸ restrict_open (Open.up_le U))
  apply l.surjective_iso
  intro y
  let q : W := ⟨y.val.val,(Open.up_mem U y.val).mpr y.property⟩
  refine ⟨q,(immersion (X := space U) V).embedding.injective ((base_apply e q).trans ?_)⟩
  exact restrict_base (show W ≤ U from Open.up_le U) q

end OpenPart
end Oka.Grauert.AnalyticSpace
