module

public import ANNS.ChapterI.ManifoldRegularPoint
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # Mini-Exercise I.8.1(ii). The atlas of a slice in the ambient manifold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

/-- Local equations in smooth ambient charts with a common tangential model K. -/
structure Atlas (E F K : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (S : Set M) where
  box : S → OpenPartialHomeomorph M (F × K)
  mem : ∀ p, p.val ∈ (box p).source
  slice : ∀ p z, z ∈ (box p).source → (z ∈ S ↔ (box p z).1=0)
  smooth : ∀ p, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × K) ∞ (box p) (box p).source
  inverse : ∀ p, ContMDiffOn 𝓘(ℝ,F × K) 𝓘(ℝ,E) ∞ (box p).symm (box p).target
  model : S → (F × K) ≃L[ℝ] E

namespace Atlas
variable {E M F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {S : Set M}

variable (A : Atlas E F K S)

open scoped Classical in
def param (p : S) (v : K) : S :=
  if h : ((0 : F),v) ∈ (A.box p).target then
    ⟨(A.box p).symm (0,v),(A.slice p _ ((A.box p).map_target h)).mpr
      (congrArg Prod.fst ((A.box p).right_inv h))⟩
  else p

theorem param_val (p : S) {v : K} (hv : ((0 : F),v) ∈ (A.box p).target) :
    (A.param p v).val=(A.box p).symm (0,v) := by
  simp only [param,dite_eq_left hv]

theorem zero_pair (p z : S) (hz : z.val ∈ (A.box p).source) :
    (0,(A.box p z.val).2)=A.box p z.val :=
  Prod.ext ((A.slice p z.val hz).mp z.property).symm rfl

def chart (p : S) : OpenPartialHomeomorph S K where
  toFun z := (A.box p z.val).2
  invFun := A.param p
  source := Subtype.val ⁻¹' (A.box p).source
  target := {v | ((0 : F),v) ∈ (A.box p).target}
  map_source' z hz := (A.zero_pair p z hz).symm ▸ (A.box p).map_source hz
  map_target' v hv := by
    change (A.param p v).val ∈ (A.box p).source
    rw [A.param_val p hv]
    exact (A.box p).map_target hv
  left_inv' z hz := by
    apply Subtype.ext
    have ht : (0,(A.box p z.val).2) ∈ (A.box p).target := by
      rw [A.zero_pair p z hz]
      exact (A.box p).map_source hz
    rw [A.param_val p ht,A.zero_pair p z hz,(A.box p).left_inv hz]
  right_inv' v hv := by
    rw [A.param_val p hv,(A.box p).right_inv hv]
  open_source := (A.box p).open_source.preimage continuous_subtypeVal
  open_target := (A.box p).open_target.preimage (continuous_const.prodMk continuous_id')
  continuousOn_toFun := ((A.box p).continuousOn.comp continuous_subtypeVal.continuousOn
    (fun _ h ↦ h)).snd
  continuousOn_invFun := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact ((A.box p).continuousOn_symm.comp
      (continuous_const.prodMk continuous_id').continuousOn (fun _ h ↦ h)).congr
        (fun _ h ↦ A.param_val p h)

@[instance_reducible] def chartedSpace : ChartedSpace K S where
  atlas := range A.chart
  chartAt := A.chart
  mem_chart_source := A.mem
  chart_mem_atlas p := ⟨p,rfl⟩

theorem change_smooth (p q : S) :
    ContDiffOn ℝ ∞ ((A.chart p).symm.trans (A.chart q))
      ((A.chart p).symm.trans (A.chart q)).source := by
  let D := ((A.chart p).symm.trans (A.chart q)).source
  have h₁ : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (Subtype.val ∘ (A.chart p).symm) D :=
    ((A.inverse p).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (show MapsTo (fun v : K ↦ ((0 : F),v)) D (A.box p).target from fun _ hz ↦ hz.1)).congr fun _ hz ↦ A.param_val p hz.1
  have h₂ := (A.smooth q).comp h₁ (show MapsTo (Subtype.val ∘ (A.chart p).symm) D
    (A.box q).source from fun _ hz ↦ hz.2)
  exact (contDiff_snd.contMDiff.comp_contMDiffOn h₂).contDiffOn

theorem isManifold : letI := A.chartedSpace; IsManifold 𝓘(ℝ,K) ∞ S := by
  let := A.chartedSpace
  apply isManifold_of_contDiffOn
  rintro e e' ⟨p,rfl⟩ ⟨q,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,preimage_id,range_id,inter_univ] using A.change_smooth p q

end Atlas

end ANNS.SmoothSlices
