module

public import ANNS.ChapterI.NormalChartEndpoint

/-! # I.8.4. Local smooth two-sided inverse of the exponential on the normal bundle -/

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
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y] in
theorem zero_continuous : Continuous (zeroSection g F i) := by
  have hz : Continuous (zeroVector (E:=E) (M:=M)) :=
    Bundle.Trivialization.continuous_zeroSection ℝ (F:=E) (E:=fun x : M ↦ TangentSpace JM x)
  exact (continuous_id.prodMk (hz.comp hi.contMDiff.continuous)).subtype_mk _

variable [T2Space M]

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y] in
theorem normal_zero : onNormal g F i (zeroSection g F i p)=i p := exp_on_zero g _

include hi in
theorem normal_local_inverse :
    LocalInverse (onNormal g F i) (SmoothPair (A:=E) F) (zeroSection g F i p) := by
  obtain ⟨e,he,heq,hs⟩ := joint_inverse g hi p
  let x : F × E := (chartAt F p p,0)
  let k (m : M) : Dual F × E := (0,chartAt E (i p) m)
  have hk : k (i p)=e x := (joint_center g (F:=F) (i:=i) p).symm.trans (heq x).symm
  have hm : k (i p) ∈ e.target := hk.symm ▸ e.map_source he
  let u (m : M) := e.symm (k m)
  have hu : Tendsto u (𝓝 (i p)) (𝓝 x) := by
    have hc : ContinuousAt k (i p) :=
      continuousAt_const.prodMk ((chartAt E (i p)).continuousAt (mem_chart_source _ _))
    have ht := ((e.continuousAt_symm hm).comp hc).tendsto
    rwa [comp_apply,hk,e.left_inv he] at ht
  let d := decode F E i p ∘ u
  refine ⟨d,?_,?_⟩
  · filter_upwards [joint_normal g hi p,decode_encode g (i:=i) (F:=F) p,
      (encode_normal_tendsto g (i:=i) (F:=F) p).eventually (e.open_source.mem_nhds he)] with z hz h₀ h₁
    have hh : e (encode F E i p z.val)=k (onNormal g F i z) := (heq _).trans hz
    change decode F E i p (e.symm (k (onNormal g F i z)))=_
    rw [← hh,e.left_inv h₁,h₀]

  · rw [normal_zero]
    have hc : ContinuousAt k (i p) :=
      continuousAt_const.prodMk ((chartAt E (i p)).continuousAt (mem_chart_source _ _))
    filter_upwards [hu.eventually (smooth_decode hi p),hu.eventually (constraint_near g hi p),
      hu.eventually (decode_exp g hi p),hc.preimage_mem_nhds (e.open_target.mem_nhds hm),
      (chartAt E (i p)).open_source.mem_nhds (mem_chart_source _ _)] with m hd hc' he' ht hm'
    have hj : joint g F i p (u m)=k m := (heq _).symm.trans (e.right_inv ht)
    have h₀ : decode F E i p (u m) ∈ normalSet g F i := hc'.mpr (congrArg Prod.fst hj)
    have h₁ : exponential g (decode F E i p (u m)).2=m := by
      rw [he'.1,hj]
      exact (chartAt E (i p)).left_inv hm'
    have h₂ : ContMDiffAt JM 𝓘(ℝ,Dual F × E) ∞ k m :=
      contMDiffAt_const.prodMk_space ((contMDiffOn_chart (I:=JM) (x:=i p)).contMDiffAt
        ((chartAt E (i p)).open_source.mem_nhds hm'))
    have h₃ : ContMDiffAt JM 𝓘(ℝ,F × E) ∞ u m :=
      (hs.contDiffAt (e.open_target.mem_nhds ht)).contMDiffAt.comp m h₂
    have h₄ := hd.1.comp m h₃
    have h₅ := hd.2.comp m h₃
    exact ⟨h₄.continuousAt.prodMk h₅.continuousAt,⟨h₄,h₅⟩,⟨_,h₀⟩,rfl,h₁⟩

end ANNS.NormalTube
