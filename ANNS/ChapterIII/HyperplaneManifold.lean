module

public import ANNS.ChapterIII.ProjectiveDuality
public import ANNS.ChapterIII.ComplexCoverings

/-! # ANNS III.2.3(iii). Complex structure transported by the kernel bijection -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveAtlas

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

open Module
variable [FiniteDimensional ℂ E]

namespace Hyperplane

instance topology : TopologicalSpace (Hyperplane E) :=
  TopologicalSpace.induced ((forgetContinuous E).trans (duality E)).symm inferInstance

def dualHomeo (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    ℙ ℂ (E →L[ℂ] ℂ) ≃ₜ Hyperplane E :=
  (((forgetContinuous E).trans (duality E)).symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm

theorem dualHomeo_mk (l : E →L[ℂ] ℂ) (hl : l ≠ 0) :
    (dualHomeo E (Projectivization.mk ℂ l hl)).carrier = LinearMap.ker l.toLinearMap :=
  duality_mk l.toLinearMap (fun he ↦ hl (ContinuousLinearMap.ext fun z ↦ LinearMap.congr_fun he z))

instance compact : CompactSpace (Hyperplane E) := (dualHomeo E).compactSpace

instance hausdorff : T2Space (Hyperplane E) := (dualHomeo E).t2Space

instance secondCountable : SecondCountableTopology (Hyperplane E) := by
  let := countable (E := E →L[ℂ] ℂ)
  exact (dualHomeo E).symm.secondCountableTopology

def structureAtlas (h : finrank ℂ E = n+1) : Atlas (Hyperplane E) :=
  Lift.atlas (atlas (dualFrame h)) (dualHomeo E).symm.isLocalHomeomorph

def kernelBiholo (h : finrank ℂ E = n+1) :
    (atlas (dualFrame h)).Biholo (structureAtlas h) where
  e := (dualHomeo E).toEquiv
  hol p := by
    apply Lift.lift _ _ ((dualHomeo E).continuous.continuousAt)
    apply (identity _ p).congr
    exact Eventually.of_forall fun z ↦ ((dualHomeo E).symm_apply_apply z).symm
  inv := Lift.projection _ _

theorem example_2_3_hyperplanes (h : finrank ℂ E = n+1) :
    IsComplexManifold (structureAtlas h).object ∧ PureDim (structureAtlas h).object n ∧
      CompactSpace (Hyperplane E) :=
  ⟨(structureAtlas h).manifold,(Atlas.pure_iff _).mpr (Lift.pure _ _ (pure _)),inferInstance⟩

end Hyperplane

end ProjectiveAtlas

end ANNS.ChapterIII.ComplexGeometry
