module

public import ANNS.ChapterI.SmoothSupported
public import ANNS.ChapterI.FrechetClosedGraph
public import Mathlib.Analysis.Distribution.TestFunction

/-! # Complete fixed-support spaces with general complete normed coefficients

The topology is mathlib's original derivative-seminorm topology. Uniform
limits of all jets give a smooth limit with the same support. Closed graph
then detects continuity of fixed-stage operators from point evaluations.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.SmoothVectorFunctions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set E} (hU : IsOpen U)
    {f : ι → E → F} {G : E → FormalMultilinearSeries ℝ E F}

include hU in
theorem hasTaylorSeries_of_locallyUniform_jet
    (hf : ∀ a,ContDiffOn ℝ ∞ (f a) U)
    (hG : ∀ m : ℕ,TendstoLocallyUniformlyOn
      (fun a x ↦ iteratedFDerivWithin ℝ m (f a) U x) (fun x ↦ G x m) l U) :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ (G x 0).curry0) G U := by
  apply (hasFTaylorSeriesUpToOn_top_iff' le_rfl).mpr
  refine ⟨fun _ _ ↦ rfl,fun m x hx ↦ ?_⟩
  have hc := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (m+1) ↦ E) F).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hG (m+1))
  have hd : ∀ a,∀ y ∈ U,HasFDerivAt (iteratedFDerivWithin ℝ m (f a) U)
      (iteratedFDerivWithin ℝ (m+1) (f a) U y).curryLeft y := by
    intro a y hy
    exact (((hf a).differentiableOn_iteratedFDerivWithin (m := m)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) hU.uniqueDiffOn y hy).hasFDerivWithinAt).hasFDerivAt
        (hU.mem_nhds hy)
  exact (hasFDerivAt_of_tendstoLocallyUniformlyOn hU hc hd
    (fun y hy ↦ (hG m).tendsto_at hy) hx).hasFDerivWithinAt

include hU in
theorem smooth_of_locallyUniform_jet
    (hf : ∀ a,ContDiffOn ℝ ∞ (f a) U)
    (hG : ∀ m : ℕ,TendstoLocallyUniformlyOn
      (fun a x ↦ iteratedFDerivWithin ℝ m (f a) U x) (fun x ↦ G x m) l U) :
    ContDiffOn ℝ ∞ (fun x ↦ (G x 0).curry0) U ∧
      ∀ m x,x ∈ U → G x m=iteratedFDerivWithin ℝ m (fun x ↦ (G x 0).curry0) U x := by
  have h := hasTaylorSeries_of_locallyUniform_jet hU hf hG
  exact ⟨h.contDiffOn,fun m x hx ↦
    h.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hU.uniqueDiffOn hx⟩

end ANNS.SmoothVectorFunctions

namespace ANNS.SmoothVectorSupported

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (K : Compacts E)

abbrev Space := ContDiffMapSupportedIn E F ⊤ K

def fullJet : Space (F := F) K →L[ℂ]
    (∀ m : ℕ,BoundedContinuousFunction E (E [×m]→L[ℝ] F)) :=
  ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℂ ⊤)

theorem fullJet_isUniformEmbedding : IsUniformEmbedding (fullJet (F := F) K) :=
  ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℂ

theorem fullJet_range_closed : IsClosed (range (fullJet (F := F) K)) := by
  classical
  let : ∀ m : ℕ,FirstCountableTopology (BoundedContinuousFunction E (E [×m]→L[ℝ] F)) :=
    fun _ ↦ inferInstance
  apply IsSeqClosed.isClosed
  intro z g hz hzg
  choose f hf using hz
  have hzf : z=fun a ↦ fullJet K (f a) := funext (fun a ↦ (hf a).symm)
  rw [hzf] at hzg
  have hlim (m : ℕ) : Tendsto (fun a ↦ ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m (f a))
      atTop (𝓝 (g m)) := (continuous_apply m).tendsto g |>.comp hzg
  have hraw (m : ℕ) : TendstoUniformly
      (fun a x ↦ iteratedFDeriv ℝ m (f a) x) (fun x ↦ g m x) atTop := by
    have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hlim m)
    simpa only [ContDiffMapSupportedIn.structureMapCLM_top_apply] using h
  have hlocal (m : ℕ) : TendstoLocallyUniformlyOn
      (fun a x ↦ iteratedFDerivWithin ℝ m (f a) univ x) (fun x ↦ g m x) atTop univ := by
    simpa only [iteratedFDerivWithin_univ] using (hraw m).tendstoLocallyUniformly.tendstoLocallyUniformlyOn
  obtain ⟨hsmooth,hderiv⟩ := SmoothVectorFunctions.smooth_of_locallyUniform_jet isOpen_univ
    (fun a ↦ (f a).contDiff.contDiffOn) hlocal
  have hzout (x : E) (hx : x ∉ K) : g 0 x=0 := by
    have hzero (a : ℕ) : iteratedFDeriv ℝ 0 (f a) x=0 := by
      ext v
      simpa only [iteratedFDeriv_zero_apply,zero_apply,Pi.zero_apply] using (f a).zero_on_compl hx
    exact tendsto_nhds_unique ((hraw 0).tendsto_at x) (by
      simpa only [hzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : E [×0]→L[ℝ] F)) atTop (𝓝 0)))
  let η : Space (F := F) K := ⟨fun x ↦ (g 0 x).curry0,contDiffOn_univ.mp hsmooth,by
    intro x hx
    simp [hzout x hx]⟩
  refine ⟨η,?_⟩
  funext m
  apply BoundedContinuousFunction.ext
  intro x
  change ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m η x=g m x
  rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
  symm
  change g m x=iteratedFDeriv ℝ m (fun x ↦ (g 0 x).curry0) x
  simpa only [iteratedFDerivWithin_univ] using hderiv m x (mem_univ x)

theorem completeSpace [CompleteSpace F] : CompleteSpace (Space (F := F) K) :=
  (fullJet_isUniformEmbedding (F := F) K).isUniformInducing.completeSpace
    (fullJet_range_closed (F := F) K).isComplete

theorem firstCountable : FirstCountableTopology (Space (F := F) K) :=
  (ContDiffMapSupportedIn.withSeminorms ℂ E F ⊤ K).firstCountableTopology

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
    [CompleteSpace F] [CompleteSpace G] (L : Compacts V)

theorem continuous_of_evaluations (T : Space (F := F) K →ₗ[ℂ] Space (F := G) L)
    (hT : ∀ x,Continuous (fun η ↦ T η x)) : Continuous T := by
  let : CompleteSpace (Space (F := F) K) := completeSpace K
  let : CompleteSpace (Space (F := G) L) := completeSpace L
  let : FirstCountableTopology (Space (F := F) K) := firstCountable K
  let : FirstCountableTopology (Space (F := G) L) := firstCountable L
  apply FrechetClosedGraph.continuous_of_graph_closed (T.restrictScalars ℝ)
  have hc : IsClosed {p : Space (F := F) K × Space (F := G) L | ∀ x,p.2 x=T p.1 x} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      ((show Continuous (fun η : Space (F := G) L ↦ η x) from continuous_eval_const x).comp continuous_snd)
      ((hT x).comp continuous_fst)
  convert hc using 1
  ext p
  change p.2=T p.1 ↔ ∀ x,p.2 x=T p.1 x
  exact ⟨fun h x ↦ congrArg (fun η : Space (F := G) L ↦ η x) h,ContDiffMapSupportedIn.ext⟩

end ANNS.SmoothVectorSupported

namespace ANNS.VectorTestFunctions

variable {E F V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
    (U : Opens E) (W : Opens V) (T : TestFunction U F ⊤ →ₗ[ℂ] TestFunction W G ⊤)

def fixedStage (K : Compacts E) (hKU : (K : Set E) ⊆ U) (L : Compacts V)
    (hL : ∀ η : SmoothVectorSupported.Space (F := F) K,
      tsupport (T (TestFunction.ofSupportedIn hKU η)) ⊆ L) :
    SmoothVectorSupported.Space (F := F) K →ₗ[ℂ] SmoothVectorSupported.Space (F := G) L where
  toFun η := ⟨T (TestFunction.ofSupportedIn hKU η),(T (TestFunction.ofSupportedIn hKU η)).contDiff,
    fun _ hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hL η h))⟩
  map_add' η ζ := by
    apply ContDiffMapSupportedIn.ext
    intro x
    exact congrArg (fun f : TestFunction W G ⊤ ↦ f x)
      ((T.comp (TestFunction.ofSupportedInCLM ℂ hKU).toLinearMap).map_add η ζ)
  map_smul' z η := by
    apply ContDiffMapSupportedIn.ext
    intro x
    exact congrArg (fun f : TestFunction W G ⊤ ↦ f x)
      ((T.comp (TestFunction.ofSupportedInCLM ℂ hKU).toLinearMap).map_smul z η)

theorem continuous_of_fixedSupport [CompleteSpace F] [CompleteSpace G]
    (hsupport : ∀ (K : Compacts E) (hKU : (K : Set E) ⊆ U),
      ∃ L : Compacts V,(L : Set V) ⊆ W ∧
        ∀ η : SmoothVectorSupported.Space (F := F) K,
          tsupport (T (TestFunction.ofSupportedIn hKU η)) ⊆ L)
    (heval : ∀ (K : Compacts E) (hKU : (K : Set E) ⊆ U) (x : V),
      Continuous (fun η : SmoothVectorSupported.Space (F := F) K ↦
        T (TestFunction.ofSupportedIn hKU η) x)) : Continuous T := by
  apply (TestFunction.continuous_iff_continuous_comp T).mpr
  intro K hKU
  obtain ⟨L,hLW,hL⟩ := hsupport K hKU
  have hc := SmoothVectorSupported.continuous_of_evaluations K L
    (fixedStage U W T K hKU L hL) (heval K hKU)
  exact ((TestFunction.ofSupportedInCLM ℂ hLW).continuous.comp hc).congr (fun η ↦ by
    apply TestFunction.ext
    intro x
    rfl)

end ANNS.VectorTestFunctions


