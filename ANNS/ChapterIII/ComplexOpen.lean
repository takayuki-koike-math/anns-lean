module

public import ANNS.ChapterIII.LiftHolomorphic
public import ANNS.ChapterIII.IntrinsicFunctions

/-! # ANNS III.2.3(i). The actual restriction of a locally ringed space over ℂ -/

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

namespace Modeled

variable (h : Modeled R) (W : Opens R.space)

def onOpen : Atlas W :=
  Lift.atlas h.atlas W.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

theorem onOpen_dim (p : W) : (h.onOpen W).dim p = h.dimension p.val := rfl

theorem onOpen_map : (h.onOpen W).Regular h.atlas (Subtype.val : W → R.space) :=
  Lift.projection _ _

def includeOpen : (h.onOpen W).object ⟶ R :=
  morphism (h.onOpen_map W) ≫ h.identification.hom

theorem includeOpen_base (z : W) : (h.includeOpen W).val.base z = z.val := rfl

theorem includeOpen_immersion :
    LocallyRingedSpace.IsOpenImmersion (h.includeOpen W).val := by
  have : LocallyRingedSpace.IsOpenImmersion (morphism (h.onOpen_map W)).val :=
    immersion _ W.isOpen.isOpenEmbedding_subtypeVal (Lift.reflects _ _)
  change LocallyRingedSpace.IsOpenImmersion
    ((morphism (h.onOpen_map W)).val ≫ (LocRingSpC.forget.mapIso h.identification).hom)
  infer_instance

def onOpenIso : (h.onOpen W).object ≅ R.restrict W := by
  have := h.includeOpen_immersion W
  have : LocallyRingedSpace.IsOpenImmersion (inclusion R W).val :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict _ _
  exact sameRange (h.includeOpen W) (inclusion R W) rfl

include h in
theorem restrict : Modeled (R.restrict W) :=
  (h.onOpen W).modeled.ofIso (h.onOpenIso W)

end Modeled

theorem example_2_3_open (h : IsComplexManifold R) (W : Opens R.space) :
    IsComplexManifold (R.restrict W) := by
  let := h.hausdorff
  let := h.countable
  exact ⟨inferInstanceAs (T2Space W),inferInstanceAs (SecondCountableTopology W),
    h.chart.restrict W⟩

end ANNS.ChapterIII.ComplexGeometry
