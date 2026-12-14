module

public import ANNS.ChapterI.GreeneInteriorApproximation

/-! # Uniform harmonic approximation on a larger precompact window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

open scoped RealInnerProductSpace
variable {V D : Set M} {z u : Lp ℝ 2 μ}
variable [PreconnectedSpace M] [NoncompactSpace M]


variable [FirstCountableTopology M]

theorem runge_window (hμ : IsRiemannianVolume n μ) (ho : IsOpen U) (hf : Harmonic n U f)
    (hd : IsCompact D) (hh : NoHoles D) (hu : D ⊆ U)
    (hk : IsCompact K) (hs : K ⊆ interior D)
    (hv : IsOpen V) (hc : IsCompact (closure V)) (hv' : K ⊆ V)
    (ε : ℝ) (hε : 0 < ε) : ∃ v,Harmonic n V v ∧ ∀ p ∈ K,|v p - f p| < ε := by
  let W := interior D ∩ V
  have hw : IsOpen W := isOpen_interior.inter hv
  have hk' : K ⊆ W := subset_inter hs hv'
  have hd' : W ⊆ D := inter_subset_left.trans interior_subset
  obtain ⟨a,ha,he⟩ := extend hd ho hu hf.1
  have hz : tsupport (lap n a) ⊆ Dᶜ := by
    intro p hp hp'
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp
    filter_upwards [(he p hp').eventuallyEq_nhds,ho.mem_nhds (hu hp')] with q hq hq'
    exact (lap_congr n hq).trans (hf.2 hq')
  obtain ⟨C,hC,hm⟩ := interior_bound hμ hw hk hk'
  have ha' := ha.mono (subset_univ U)
  obtain ⟨u,hsol,b,hb,hb'⟩ := runge_l2 hμ hc hd hh ha' hz (ε / C) (by positivity)
  obtain ⟨v,hvsol,hvrep⟩ := solution_rep hμ hv hsol
  have ha0 : EqOn (lap n a) 0 W :=
    fun _ hp ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hz h (hd' hp))
  have ht := hb.mono (compl_subset_compl.mpr hd')
  have h0 : EqOn (lap n b) 0 W := fun p hp ↦ (test_outside ht p hp).2
  have hmem := (solutions n μ W).sub_mem (solves_test hμ ha' ha0)
    ((solutions n μ W).add_mem (solutions_mono inter_subset_right hsol)
      (solves_test hμ (ht.mono (subset_univ _)) h0))
  have hvc := hvsol.1.continuousOn.mono (show W ⊆ V from inter_subset_right)
  have he' := hm _ hmem (a-v) (ha.smooth.continuous.continuousOn.sub hvc)
    (error_rep hμ hw ha' ht hvc (fun g hg ↦ hvrep g (hg.mono inter_subset_right)))
  refine ⟨v,hvsol,fun p hp ↦ ?_⟩
  have he'' := (he' p hp).trans_lt ((lt_div_iff₀' hC).mp hb')
  rwa [Pi.sub_apply,(he _ (interior_subset (hs hp))).eq_of_nhds,abs_sub_comm] at he''


end Beltrami

end ANNS.GreeneWu
