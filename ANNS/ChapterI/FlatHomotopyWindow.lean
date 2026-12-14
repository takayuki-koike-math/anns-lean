module

public import ANNS.ChapterI.ManifoldHomotopyData
public import ANNS.ChapterI.FlatHomotopyTheorem

/-! # I.8.42. Reparametrization from a neighborhood of the closed cylinder without changing transport. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

open CousinData CousinData.Cocycle LinearOpenPresheaf
variable {ι T M G : Type*} [TopologicalSpace T] [TopologicalSpace M]
    [Group G] [TopologicalSpace G] {d : Cocycle ι (T × M) G} {U V : Opens M}

open NativeOpenFlat
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]


attribute [local instance] charts smooth

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,ℝ × E)

variable {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
variable {X V₀ : Type*} [TopologicalSpace X] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] [ChartedSpace V₀ X] [IsManifold 𝓘(ℝ,V₀) ∞ X]
    (c : Cocycle ι X G) (hc : c.IsFlat)
    (H : ManifoldHomotopy.Data (E:=V₀) (M:=X) (V:=E) (N:=M))
local notation "K" => 𝓘(ℝ,V₀)

def timeParam (t : ℝ) : unitInterval :=
  ⟨Real.smoothTransition t,Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩

theorem timeParam_continuous : Continuous timeParam :=
  Real.smoothTransition.continuous.subtype_mk _

theorem timeParam_zero : timeParam 0=0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos le_rfl)
theorem timeParam_one : timeParam 1=1 := Subtype.ext (Real.smoothTransition.one_of_one_le le_rfl)

def closedCylinder : C(unitInterval × M,X) where
  toFun z := H.map (z.1,z.2)
  continuous_toFun := H.smooth.continuousOn.comp_continuous
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
    (fun z ↦ H.cylinder ⟨by rw [uIcc_of_le zero_le_one];exact z.1.property,mem_univ _⟩)

def slowed : C(ℝ × M,X) :=
  (closedCylinder H).comp ⟨fun z ↦ (timeParam z.1,z.2),
    (timeParam_continuous.comp continuous_fst).prodMk continuous_snd⟩

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,V₀) ∞ X] [FiniteDimensional ℝ V₀]

theorem slowed_smooth : ContMDiff L K ∞ (slowed H) := by
  rw [modelWithCornersSelf_prod]
  exact H.smooth.comp_contMDiff
    ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    (fun z ↦ H.cylinder ⟨by rw [uIcc_of_le zero_le_one];exact (timeParam z.1).property,mem_univ _⟩)

theorem endpoints_slowed (t : ℝ) (ht : t=0 ∨ t=1) (y : M) :
    slowed H (t,y)=H.map (t,y) := by
  change H.map (Real.smoothTransition t,y)=_
  rcases ht with rfl | rfl
  · rw [Real.smoothTransition.zero_of_nonpos le_rfl]
  rw [Real.smoothTransition.one_of_one_le le_rfl]

theorem inverseTransport_closed (x : M) : ∃ w : unitInterval → G,
    IsTransport c (fun t : unitInterval ↦ H.map (t,x)) 0 w ∧
      (inverseTransport c hc (slowed H) 0 1 E).val x=(w 1)⁻¹ := by
  obtain ⟨u,hu,he⟩ := inverseTransport_spec c hc (slowed H) 0 1 E x
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace
    (nonempty_Icc.mpr zero_le_one)
  have hw := along_homotopy c hc E (closedCylinder H) 0 x
  have h := hu.unique (hw.reparam timeParam timeParam_continuous timeParam_zero)
  refine ⟨_,hw,?_⟩
  rw [he,h,comp_apply,timeParam_one]

end ANNS.FlatMaps
