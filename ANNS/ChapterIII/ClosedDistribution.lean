module

public import ANNS.ChapterIII.DistributionLocality

/-! # ANNS III.2.114. The distributional Cauchy–Riemann kernel on an arbitrary open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent Patching

theorem restrict_trans (h : U ≤ V) (k : V ≤ Ω) (S : Current Ω) :
    restrictScalar h (restrictScalar k S) = restrictScalar (h.trans k) S :=
  (distributionComplex n).trans h k S

theorem agree_of_restrict {T : Current Ω} (h : U ≤ Ω) (k : V ≤ Ω)
    {a : Scalar U} {b : Scalar V} (ha : restrictScalar h T = smoothDistr U a)
    (hb : restrictScalar k T = smoothDistr V b) (hz : z ∈ U) (hv : z ∈ V) :
    a.val z = b.val z := by
  have he : regionMap (show U ⊓ V ≤ U from inf_le_left) a = regionMap inf_le_right b := by
    apply smoothDistr_injective
    rw [← smoothDistr_restrict,← smoothDistr_restrict,← ha,← hb,restrict_trans,restrict_trans]
  have hm : z ∈ U ⊓ V := ⟨hz,hv⟩
  rw [← (regionMap_eq inf_le_left a hm).self_of_nhds,he,(regionMap_eq inf_le_right b hm).self_of_nhds]

theorem CR.holomorphic {T : Current Ω} (h : CR T) :
    ∃! a : Scalar Ω,AnalyticOnNhd ℂ a.val Ω ∧ T = smoothDistr Ω a := by
  choose D hd hi u hu he using fun y : Ω ↦ h.holomorphic_near y.property
  let f : H n → ℂ := fun z ↦ if hz : z ∈ Ω then (u ⟨z,hz⟩).val z else 0
  have heq (y : Ω) (z : H n) (hz : z ∈ D y) : f z = (u y).val z := by
    have hm := hi y hz
    rw [show f z = (u ⟨z,hm⟩).val z from dite_eq_left hm]
    exact agree_of_restrict _ _ (he _) (he y) (hd _) hz
  have hf : AnalyticOnNhd ℂ f Ω := by
    intro z hz
    let y : Ω := ⟨z,hz⟩
    have ht : f =ᶠ[𝓝 z] (u y).val := ((D y).isOpen.eventually_mem (hd y)).mono (heq y)
    exact (hu y z (hd y)).congr ht.symm
  let a : Scalar Ω := ⟨f,fun z hz ↦ ((hf z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt,
    fun _ hz ↦ dite_eq_right hz⟩
  have ht : T = smoothDistr Ω a := by
    apply local_ext
    intro z hz
    let y : Ω := ⟨z,hz⟩
    refine ⟨D y,hd y,hi y,?_⟩
    rw [he y,smoothDistr_restrict]
    apply congrArg (smoothDistr (D y))
    apply scalar_ext
    intro w hw
    rw [(regionMap_eq _ a hw).self_of_nhds]
    exact (heq y w hw).symm
  exact ⟨a,⟨hf,ht⟩,fun _ hb ↦ smoothDistr_injective Ω (hb.2.symm.trans ht)⟩

end ANNS.ChapterIII.LocalDolbeault
