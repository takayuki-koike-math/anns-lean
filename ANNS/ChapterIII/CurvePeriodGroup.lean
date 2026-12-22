module

public import ANNS.ChapterIII.CurveOrbitCover

/-! # ANNS III.2.178. The period group and its quotient covering -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

structure PeriodicCover (p : ℂ → X) : Prop where
  quotient : Topology.IsQuotientMap p
  injective : ∃ U ∈ 𝓝 (0:ℂ), InjOn p U
  translate : ∀ {z w}, p z = p w → ∀ u, p (u+z) = p (u+w)

namespace PeriodicCover

variable (h : PeriodicCover p)

def periods : AddSubgroup ℂ where
  carrier := {z | p z = p 0}
  zero_mem' := rfl
  add_mem' := by
    intro z w hz hw
    exact (h.translate hw z).trans (by simpa using (show p z = p 0 from hz))
  neg_mem' := by
    intro z hz
    simpa using (h.translate hz (-z)).symm

theorem fiber : p z = p w ↔ w + -z ∈ h.periods := by
  change _ ↔ p (w + -z) = p 0
  constructor
  · intro he
    simpa [add_comm] using (h.translate he (-z)).symm
  · intro he
    simpa [add_left_comm] using (h.translate he z).symm

theorem discrete : DiscreteTopology h.periods := by
  obtain ⟨U,hU,hi⟩ := h.injective
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  apply isOpen_iff_mem_nhds.mpr
  rintro a (rfl : a = 0)
  have ht : ContinuousAt (fun z : h.periods => (z:ℂ)) 0 := continuous_subtypeVal.continuousAt
  filter_upwards [ht.preimage_mem_nhds hU] with w hw
  exact Subtype.ext (hi hw (mem_of_mem_nhds hU) w.property)

theorem cover : IsAddQuotientCoveringMap p h.periods :=
  h.quotient.isAddQuotientCoveringMap_of_addSubgroup h.periods
    (isDiscrete_iff_discreteTopology.mpr h.discrete) h.fiber

end PeriodicCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
