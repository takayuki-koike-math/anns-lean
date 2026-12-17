module

public import ANNS.ChapterIII.LiftHolomorphic
public import ANNS.ChapterIII.ManifoldMaps

/-! # ANNS III.2.3(ii). Complex structures on second-countable covering spaces -/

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

theorem covering_hausdorff [T2Space Y] {p : X → Y} (hp : IsCoveringMap p) : T2Space X := by
  constructor
  intro u v hne
  by_cases he : p u = p v
  · exact hp.isSeparatedMap _ _ he hne
  obtain ⟨s,t,hs,ht,hu,hv,hd⟩ := t2_separation he
  exact ⟨p ⁻¹' s,p ⁻¹' t,hs.preimage hp.continuous,ht.preimage hp.continuous,
    hu,hv,Disjoint.preimage p hd⟩

theorem example_2_3_covering [SecondCountableTopology X] (h : IsComplexManifold R)
    {p : X → R.space} (hp : IsCoveringMap p) :
    ∃ A : Atlas X, IsComplexManifold A.object ∧
      Lift.LocalBiholo h.chart.atlas hp.isLocalHomeomorph A ∧
      (∀ z, A.dim z = h.chart.dimension (p z)) ∧
      ∀ B, Lift.LocalBiholo h.chart.atlas hp.isLocalHomeomorph B → B.Equivalent A := by
  let := h.hausdorff
  let := covering_hausdorff hp
  let A := Lift.atlas h.chart.atlas hp.isLocalHomeomorph
  exact ⟨A,A.manifold,Lift.localBiholo _ _,fun _ ↦ rfl,fun _ hB ↦ Lift.unique _ _ hB⟩

theorem covering_pure [T2Space Y] [SecondCountableTopology X] (B : Atlas Y)
    (hB : B.Pure n) {p : X → Y} (hp : IsCoveringMap p) :
    IsComplexManifold (Lift.atlas B hp.isLocalHomeomorph).object ∧
      PureDim (Lift.atlas B hp.isLocalHomeomorph).object n := by
  let := covering_hausdorff hp
  exact ⟨(Lift.atlas B hp.isLocalHomeomorph).manifold,
    (Atlas.pure_iff _).mpr (Lift.pure B _ hB)⟩

end ANNS.ChapterIII.ComplexGeometry
