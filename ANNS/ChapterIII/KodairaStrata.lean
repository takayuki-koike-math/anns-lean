module

public import ANNS.ChapterIII.LiftCurvaturePositive
public import ANNS.ChapterIII.PureKodairaVanishing

/-! # ANNS III.2.119. The clopen pieces of fixed dimension and the canonical twist on each of them -/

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

namespace Kodaira

open Atlas HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.ChapterII.Ringed
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000


variable {A : Atlas X}

def piece (A : Atlas X) (n : ℕ) : Opens X :=
  ⟨{x | A.dim x = n},(A.dim_locallyConstant.isClopen_fiber n).isOpen⟩

theorem piece_closed (A : Atlas X) (n : ℕ) : IsClosed (piece A n : Set X) :=
  (A.dim_locallyConstant.isClopen_fiber n).isClosed

theorem piece_pure (A : Atlas X) (n : ℕ) :
    (A.openAtlas (piece A n)).Pure n := fun x ↦ x.property

theorem finite_range (A : Atlas X) [CompactSpace X] : (range A.dim).Finite :=
  (isCompact_range A.dim_locallyConstant.continuous).finite_of_discrete

theorem piece_cover (A : Atlas X) : ⨆ i : range A.dim,piece A i.val = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨⟨A.dim x,x,rfl⟩,rfl⟩

variable (L : Object A 1) (n : ℕ)

abbrev localMap (A : Atlas X) (n : ℕ) :=
  (piece A n).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

abbrev restriction : Object (A.openAtlas (piece A n)) 1 :=
  L.data.pullObject (Lift.projection A (localMap A n))

abbrev twist := canonicalTwist (piece_pure A n) (restriction L n)

theorem vanishing_piece [T2Space X] [CompactSpace X]
    (h : L.data.Metric) (hp : h.IsPositive) :
    Cartan.PositiveVanishing (twist L n).sheaf := by
  have : CompactSpace (piece A n) := isCompact_iff_compactSpace.mp (piece_closed A n).isCompact
  exact theorem_2_119_pure (piece_pure A n) (restriction L n)
    (LocalIsomorphism.metric h (localMap A n)) (LocalIsomorphism.positive h (localMap A n) hp)

end Kodaira

end ANNS.ChapterIII.ComplexGeometry
