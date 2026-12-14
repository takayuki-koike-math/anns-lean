module

public import ANNS.ChapterI.ComplexTorusSmallCharts

/-! # The existing oriented atlas integral is the actual torus Haar integral

Each term of the constructed finite smooth partition is compared by the
proved measure-preserving chart inverse. Summing the actual partition
weights then gives Haar integration. The atlas integral is not postulated
or replaced by an unrelated measure integral.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ComplexTorusNative
open WeakWirtinger

theorem smallChart_weighted_integral {n : ℕ} (a : Space n)
    (f : TorusL2.Torus (2*n) → ℂ) (hf : Continuous f)
    (w : TorusL2.Torus (2*n) → ℝ) (hw : Continuous w)
    (hs : tsupport w ⊆ (smallChart a).source) :
    OrientedAtlasIntegral.chartIntegral (smallChart a) volume
      (fun y ↦ f (ComplexTorus.quotient n y)) w=
        ∫ x,w x • f x ∂TorusL2.haar (2*n) := by
  have hmp := smallChart_measurePreserving a
  have hm : AEStronglyMeasurable (fun x ↦ w x • f x)
      ((volume.restrict (smallChart a).target).map (smallChart a).symm) := by
    rw [hmp.map_eq]
    exact (hw.smul hf).aestronglyMeasurable.restrict
  have he := (integral_map hmp.measurable.aemeasurable hm).symm
  rw [hmp.map_eq] at he
  unfold OrientedAtlasIntegral.chartIntegral
  rw [smallChart_symm] at he ⊢
  rw [he,← integral_indicator (smallChart a).open_source.measurableSet]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ (smallChart a).source
  · exact indicator_of_mem hx _
  · have hz : w x=0 := by
      by_contra hn
      exact hx (hs (subset_tsupport w (mem_support.mpr hn)))
    simp only [indicator_of_notMem hx,hz,zero_smul]

theorem atlas_integral_eq_haar {n : ℕ} (f : TorusL2.Torus (2*n) → ℂ) (hf : Continuous f) :
    OrientedAtlasIntegral.integral (smallChart (n := n)) volume (smallChart_cover n)
      (⊤ : Compacts (TorusL2.Torus (2*n))) (fun _ y ↦ f (ComplexTorus.quotient n y))=
        ∫ x,f x ∂TorusL2.haar (2*n) := by
  let P := OrientedAtlasIntegral.compactPartition (smallChart (n := n)) (smallChart_cover n)
    (⊤ : Compacts (TorusL2.Torus (2*n)))
  change (∑ i : P.Index,OrientedAtlasIntegral.chartIntegral (smallChart (P.chart i)) volume
    (fun y ↦ f (ComplexTorus.quotient n y)) (P.weight i))=_
  have hterm (i : P.Index) := smallChart_weighted_integral (P.chart i) f hf (P.weight i)
    (P.weight i).property.continuous (P.subordinate i)
  simp_rw [hterm]
  have hInt (i : P.Index) : Integrable (fun x ↦ P.weight i x • f x) (TorusL2.haar (2*n)) :=
    ((P.weight i).property.continuous.smul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hInt i)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← Finset.sum_smul,P.sum_eq_one x (by trivial),one_smul]

end ANNS.ComplexTorusNative
