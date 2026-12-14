module

import ANNS.ChapterI.MonoEquiv

/-! I.7.31 with a faithful action and one simply connected neighborhood at each point. -/

noncomputable section
open ANNS

open AlgebraicTopology CousinData CousinData.Flat

variable {X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace F] [MulAction G F]
    [FaithfulSMul G F] [ContinuousSMul G F] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (b : X)

local instance : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance

example (P Q : Presented X G F) :
    P.Isomorphic Q ↔ Conjugate (P.monodromy b) (Q.monodromy b) :=
  P.iso_iff Q b

example (h : SimpleNeighborhoods X) :
    Classes X G F ≃ RepClasses b G :=
  lemma_7_31 b h

example (h : SimpleNeighborhoods X) (ρ : (Pi1 X b)ᵐᵒᵖ →* G) :
    ((localPaths b h).bundle ρ F).monodromy b = ρ :=
  PathAtlas.monodromy_bundle _ _
