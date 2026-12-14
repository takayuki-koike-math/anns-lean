module

public import ANNS.ChapterI.NormalConstraint

/-! # I.8.4. Invertibility of the simultaneous equations at each zero vector -/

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

include hi in
omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem constraint_smooth :
    ∀ᶠ x in 𝓝 (chartAt F p p), ContDiffAt ℝ ∞ (constraint g F i p) x := by
  filter_upwards [param_regular hi p] with x hx
  have hd := hx.2.2.fderiv_right (m:=∞) (by simp)
  have hh := (localForm_smooth g (i p)).contDiffAt ((chartAt E (i p)).open_target.mem_nhds
    ((chartAt E (i p)).map_source hx.2.1))
  have ht := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=F →L[ℝ] E) (F:=Dual E →L[ℝ] Dual F)
    (n:=∞) OrthogonalSplitting.transpose
  have h₁ := ht.contDiffAt.comp x hd
  have h₂ := hh.comp x (f:=paramMap E F i p) hx.2.2
  exact h₁.clm_comp h₂

include hi in
omit [FiniteDimensional ℝ F] in
theorem joint_smooth :
    ∀ᶠ z : F × E in 𝓝 (chartAt F p p,(0:E)), ContDiffAt ℝ ∞ (joint g F i p) z := by
  let c := normal g (i p)
  let a := paramMap E F i p
  let z : F × E := (chartAt F p p,0)
  have hap : ContinuousAt a z.1 := (param_smooth hi p).self_of_nhds.continuousAt
  have hc : ContinuousAt (fun w : F × E ↦ (a w.1,w.2)) z :=
    (hap.comp (f:=Prod.fst) (x:=z) continuousAt_fst).prodMk continuousAt_snd
  have hh : (a z.1,z.2) ∈ c.family.base := by
    change (paramMap E F i p (chartAt F p p),(0:E)) ∈ _
    rw [param_center]
    exact c.inside _ c.origin
  filter_upwards [(continuous_fst.tendsto z).eventually (constraint_smooth g hi p),
    (continuous_fst.tendsto z).eventually (param_smooth hi p),
    hc.preimage_mem_nhds (c.family.open_base.mem_nhds hh)] with w ht ha hm
  exact augmented_smooth ht ha (c.family.endPoint_smooth.contDiffAt (c.family.open_base.mem_nhds hm))

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y] in
theorem joint_center :
    joint g F i p (chartAt F p p,0)=(0,chartAt E (i p) (i p)) := by
  rw [joint,augmented]
  simp only [map_zero,param_center]
  exact Prod.ext rfl ((normal g (i p)).family.zero ((normal g (i p)).inside _ (normal g (i p)).origin))

include hi in
theorem joint_inverse :
    ∃ e : OpenPartialHomeomorph (F × E) (Dual F × E),
      (chartAt F p p,0) ∈ e.source ∧ (∀ z,e z=joint g F i p z) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (joint_smooth g hi p)
  have hs : ContDiffOn ℝ ∞ (joint g F i p) U := fun z hz ↦
    (show ContDiffAt ℝ ∞ (joint g F i p) z from hU hz).contDiffWithinAt
  have hd : (fderiv ℝ (joint g F i p) (chartAt F p p,0)).IsInvertible := by
    apply augmented_invertible (constraint_smooth g hi p).self_of_nhds
      (param_smooth hi p).self_of_nhds _ _ (constraint_injective g hi p)
    · rw [param_center]
      exact (normal g (i p)).family.endPoint_smooth.contDiffAt
        ((normal g (i p)).family.open_base.mem_nhds
          ((normal g (i p)).inside _ (normal g (i p)).origin))
    · rw [param_center]
      exact (normal g (i p)).family.differential ((normal g (i p)).inside _ (normal g (i p)).origin)
  obtain ⟨e,he,_,h,_,h'⟩ := SmoothLocalInverse.exists_coordinates ho hs hx hd
  exact ⟨e,he,h,h'⟩

end ANNS.NormalTube
