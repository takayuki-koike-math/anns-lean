module

public import ANNS.ChapterI.NormalInducedSmooth
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # I.8.4. The actual diffeomorphism on open neighborhoods, including the empty case. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JY" => 𝓘(ℝ,F)
local notation "JM" => 𝓘(ℝ,E)
local notation "JT" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
local notation "TC" => chartAt (ModelProd E E)

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i) (p : Y)

namespace Neighborhood

variable {g : NativeMetric E M} (N : Neighborhood g F i)
omit [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]

variable [T2Space M]

def tube : Opens (normalSet g F i) := ⟨N.source,N.isOpen⟩

def imageTube : Opens M := ⟨onNormal g F i '' N.source,N.open_target⟩

theorem on_zero (y : Y) : onNormal g F i (zeroSection g F i y)=i y :=
  exp_on_zero g _

theorem contains_image (y : Y) : i y ∈ N.imageTube :=
  ⟨_,N.contains y,on_zero y⟩

def restriction : ↥N.tube ≃ ↥N.imageTube := by
  refine Equiv.ofBijective (fun z ↦ ⟨onNormal g F i z.val,z.val,z.property,rfl⟩) ⟨?_,?_⟩
  · exact fun x y h ↦ Subtype.ext (N.injective x.property y.property (congrArg Subtype.val h))
  rintro ⟨_,z,hz,rfl⟩
  exact ⟨⟨z,hz⟩,rfl⟩

theorem forward : letI := N.atlasModel.chartedSpace
    ContMDiff JM JM ∞ N.restriction := by
  let := N.atlasModel.chartedSpace
  apply (ContMDiff.subtypeVal_comp_iff N.imageTube _).mp
  intro x
  have h := (N.inclusion_smooth x.val).2.comp x contMDiff_subtypeVal.contMDiffAt
  have he := ((exponential_smooth g).contMDiffAt ((domain_open g).mem_nhds
    (N.domain x.val x.property))).comp x h
  exact he

theorem backward : letI := N.atlasModel.chartedSpace
    ContMDiff JM JM ∞ N.restriction.symm := by
  let := N.atlasModel.chartedSpace
  apply (ContMDiff.subtypeVal_comp_iff N.tube _).mp
  intro m
  let d := (N.restriction.symm m).val
  have hh := (N.smooth_iff (N.toChart d).symm m.val).mpr
    (N.toChart_inverse d m.property)
  apply (hh.comp m contMDiff_subtypeVal.contMDiffAt).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  apply N.injective (N.restriction.symm z).property ((N.toChart d).map_target z.property)
  exact (congrArg Subtype.val (N.restriction.apply_symm_apply z)).trans
    ((N.toChart d).right_inv z.property).symm

def diffeo : letI := N.atlasModel.chartedSpace
    Diffeomorph JM JM ↥N.tube ↥N.imageTube ∞ := by
  let := N.atlasModel.chartedSpace
  exact {toEquiv := N.restriction,contMDiff_toFun := N.forward,contMDiff_invFun := N.backward}

end Neighborhood

end ANNS.NormalTube
