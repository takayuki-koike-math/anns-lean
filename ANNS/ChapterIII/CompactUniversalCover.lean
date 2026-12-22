module

public import ANNS.ChapterIII.ComplexCoverTrivial

/-! # ANNS III.2.178. Finiteness of the fundamental group for compact universal covers -/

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

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

namespace Atlas.Lift

variable {B : Atlas Y} {p : X → Y} (hp : IsCoveringMap p)


open Path.Homotopic.Quotient ANNS.AlgebraicTopology
include hp

theorem finite_paths [SimplyConnectedSpace X] [CompactSpace X] [T1Space Y] (o : X) (y : Y) :
    Finite (Path.Homotopic.Quotient (p o) y) := by
  let E := p ⁻¹' {y}
  let _ : CompactSpace E :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hp.continuous).isCompact
  let _ : DiscreteTopology E := (hp y).discreteTopology_fiber
  let _ : Finite E := finite_of_compact_of_discrete
  let f : C(X,Y) := ⟨p,hp.continuous⟩
  let l (z : E) := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath o z.val)
  let s (z : E) : Path.Homotopic.Quotient (p o) y :=
    ((l z).map f).cast rfl (show p z.val = y from z.property).symm
  apply Finite.of_surjective s
  intro a
  let o' : ↥(p ⁻¹' {p o}) := ⟨o,rfl⟩
  let z := hp.monodromy a o'
  have he : l z = hp.liftPathQuotient a o' := Subsingleton.elim _ _
  refine ⟨z,?_⟩
  dsimp only [s]
  rw [he,hp.map_liftPathQuotient,Path.Homotopic.Quotient.cast_cast,cast_rfl_rfl]

theorem finite_pi1 [SimplyConnectedSpace X] [CompactSpace X] [T1Space Y] (o : X) :
    Finite (Pi1 Y (p o)) := by
  let _ := finite_paths hp o (p o)
  exact Finite.of_injective (fun a : Pi1 Y (p o) => a.unop.asHom)
    (fun _ _ he => MulOpposite.unop_injective (CategoryTheory.End.ext he))

end Atlas.Lift

end ANNS.ChapterIII.ComplexGeometry
