module

public import ANNS.ChapterI.NormalNeighborhoodGlobal
public import ANNS.ChapterI.InverseOnNeighborhood
public import ANNS.ChapterI.SmoothModelMaps

/-! # I.8.4. Dilation in the native tangent and normal bundles -/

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

def dilate (c : ℝ) (v : TangentBundle 𝓘(ℝ,E) M) : TM := ⟨v.proj,c • v.snd⟩

omit [FiniteDimensional ℝ E] in
theorem dilate_smooth (c : ℝ) : ContMDiff JT JT ∞ (dilate (E:=E) (M:=M) c) := by
  intro z
  obtain ⟨h₁,h₂⟩ := Bundle.contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_id : ContMDiffAt JT JT ∞ (id : TM → TM) z)
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨h₁,?_⟩
  have hc : ContMDiffAt JT 𝓘(ℝ,ℝ) ∞ (fun _ : TM ↦ c) z := contMDiffAt_const
  apply (hc.smul h₂).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro w
  simp only [dilate,TangentBundle.trivializationAt_apply,id_eq,map_smul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem continuous_dilate (z : TM) : Continuous (fun c : ℝ ↦ dilate c z) := by
  have h : ContMDiff 𝓘(ℝ,ℝ) JT ∞ (fun c : ℝ ↦ dilate c z) := by
    intro c
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨contMDiffAt_const,?_⟩
    simp only [dilate,TangentBundle.trivializationAt_apply,map_smul]
    exact (contMDiffAt_id : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ id c).smul contMDiffAt_const
  exact h.continuous

variable {g : NativeMetric E M}

def rescale (c : ℝ) (z : normalSet g F i) : normalSet g F i :=
  ⟨(z.val.1,dilate c z.val.2),z.property.1,fun u ↦ by
    simp only [dilate,map_smul,smul_apply,z.property.2,smul_zero]⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,F) ∞ Y]

theorem rescale_continuous (c : ℝ) : Continuous (rescale c : normalSet g F i → normalSet g F i) :=
  (continuous_subtypeVal.fst.prodMk ((dilate_smooth c).continuous.comp continuous_subtypeVal.snd)).subtype_mk _

theorem rescale_zero (z : normalSet g F i) :
    rescale 0 z=zeroSection g F i z.val.1 := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change dilate 0 z.val.2=zeroVector _
  simp only [dilate,zero_smul]
  exact congrArg (zeroVector (E:=E)) z.property.1

def scaleEquiv (c : ℝ) (hc : c≠0) : ↥(normalSet g F i) ≃ₜ ↥(normalSet g F i) where
  toFun := rescale c
  invFun := rescale c⁻¹
  left_inv z := by
    apply Subtype.ext
    change ((z.val.1,⟨z.val.2.proj,c⁻¹ • c • z.val.2.snd⟩) : Y × TM)=_
    rw [inv_smul_smul₀ hc]
  right_inv z := by
    apply Subtype.ext
    change ((z.val.1,⟨z.val.2.proj,c • c⁻¹ • z.val.2.snd⟩) : Y × TM)=_
    rw [smul_inv_smul₀ hc]
  continuous_toFun := rescale_continuous c
  continuous_invFun := rescale_continuous _

end ANNS.NormalTube
