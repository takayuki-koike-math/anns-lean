module

public import ANNS.ChapterI.TangentMetrizable

/-! # I.8.4. An open neighborhood of the entire zero section with open image -/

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

variable [T2Space M] [SigmaCompactSpace M]

/-- Domains carrying an actual inverse with smooth ambient coordinates. -/
structure Neighborhood (g : NativeMetric E M)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) where
  source : Set (normalSet g F i)
  isOpen : IsOpen source
  domain : ∀ z ∈ source,z.val.2 ∈ expDomain g
  contains : ∀ y,zeroSection g F i y ∈ source
  injective : InjOn (onNormal g F i) source
  open_target : IsOpen (onNormal g F i '' source)
  inverse : ∀ z ∈ source,LocalInverse (onNormal g F i) (SmoothPair (A:=E) F) z

include hi in
theorem neighborhood_exists : Nonempty (Neighborhood g F i) := by
  have : MetrizableSpace M := base_metrizable (E:=E)
  have : MetrizableSpace Y := hi.isEmbedding.metrizableSpace
  have : MetrizableSpace (TangentBundle 𝓘(ℝ,E) M) := tangent_metrizable
  let f := onNormal g F i
  let U := (fun z : normalSet g F i ↦ z.val.2) ⁻¹' expDomain g
  have hc : ContinuousOn f U :=
    (exponential_smooth g).continuousOn.comp continuous_subtypeVal.snd.continuousOn
      (fun _ h ↦ h)
  obtain ⟨N,hN,hs,hz,hin,ho,hl⟩ := shrink_inverse
    («π»:=fun z : normalSet g F i ↦ z.val.1) (σ:=zeroSection g F i)
    (F:=f) continuous_subtypeVal.fst (zero_continuous g hi) (fun _ ↦ rfl)
    hi.isEmbedding (fun p ↦ normal_zero g (i:=i) (F:=F) p) ((domain_open g).preimage continuous_subtypeVal.snd)
    hc (fun y ↦ zero_in_domain g (i y)) (fun p ↦ normal_local_inverse g hi p)
  exact ⟨⟨N,hN,fun _ h ↦ hs h,hz,hin,ho,hl⟩⟩

end ANNS.NormalTube
