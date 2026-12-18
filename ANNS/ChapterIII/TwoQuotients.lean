module

public import ANNS.ChapterIII.SubspaceMap

/-! # ANNS III.2.36. Two successive closed subspaces and one quotient by the combined equations -/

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

namespace IteratedQuotient

variable {S : LocRingSpC}

variable (I : DefiningIdeal R) (J : DefiningIdeal I.object) (K : DefiningIdeal R)
  (h : ClosedChart.Matches K J I.inclusionMap) (hi : I.Vanishes K.inclusionMap)

theorem vanishes_self (A : DefiningIdeal R) : A.Vanishes A.inclusionMap :=
  fun _ _ ↦ (A.kernel_iff _).mpr

include h hi in
theorem exists_over :
    ∃ e : J.object ≅ K.object, e.hom ≫ K.inclusionMap = J.inclusionMap ≫ I.inclusionMap := by
  let k := I.lift K.inclusionMap hi
  have ek : k ≫ I.inclusionMap = K.inclusionMap := I.lift_comp _ _
  have hk : J.Vanishes k := (h k).mpr (by rw [ek]; exact vanishes_self K)
  let v := J.lift k hk
  have ev : v ≫ J.inclusionMap ≫ I.inclusionMap = K.inclusionMap := by
    rw [← Category.assoc,show v ≫ J.inclusionMap = k from J.lift_comp _ _,ek]
  have hu := (h J.inclusionMap).mp (vanishes_self J)
  let u := K.lift (J.inclusionMap ≫ I.inclusionMap) hu
  have eu : u ≫ K.inclusionMap = J.inclusionMap ≫ I.inclusionMap := K.lift_comp _ _
  refine ⟨⟨u,v,?_,?_⟩,eu⟩
  · rw [← cancel_mono (J.inclusionMap ≫ I.inclusionMap),Category.assoc,ev,eu,Category.id_comp]
  rw [← cancel_mono K.inclusionMap,Category.assoc,eu,ev,Category.id_comp]

def iso : J.object ≅ K.object := (exists_over I J K h hi).choose

theorem iso_comp : (iso I J K h hi).hom ≫ K.inclusionMap = J.inclusionMap ≫ I.inclusionMap :=
  (exists_over I J K h hi).choose_spec

end IteratedQuotient

end ANNS.ChapterIII.ComplexGeometry
