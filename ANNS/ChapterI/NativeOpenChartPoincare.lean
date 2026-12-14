module

public import ANNS.ChapterI.NativeOpenChartForms
public import ANNS.ChapterI.NativeOpenFlatCohomology
public import ANNS.ChapterI.ContractibleOpenDeRham

/-! # I.8.43, I.8.53--54: Poincare on native flat-bundle chart domains

Every positive-degree closed form on a contractible open set contained in
one adapted chart has an actual native primitive. Contractibility is only
topological: the previously proved smoothing and homotopy integration
produce the Euclidean primitive, then the actual chart inverse reconstructs
it. The flat bundle need not be globally trivial or simply connected.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)

def chartHomeomorph : U ≃ₜ Open.domain A U j where
  toFun x := ⟨A.chart j x,⟨(A.chart j).map_source (hU x.property),by
    change (A.chart j).symm (A.chart j x.val) ∈ U
    rw [(A.chart j).left_inv (hU x.property)]
    exact x.property⟩⟩
  invFun y := ⟨(A.chart j).symm y,y.property.2⟩
  left_inv x := Subtype.ext ((A.chart j).left_inv (hU x.property))
  right_inv y := Subtype.ext ((A.chart j).right_inv y.property.1)
  continuous_toFun := Continuous.subtype_mk
    ((A.chart j).continuousOn.comp_continuous continuous_subtypeVal (fun x ↦ hU x.property)) _
  continuous_invFun := Continuous.subtype_mk
    ((A.chart j).continuousOn_symm.comp_continuous continuous_subtypeVal (fun y ↦ y.property.1)) _

theorem chartEquiv_d (p : ℕ) (α : Open.Space A U p) :
    Open.chartEquiv A U j hU (p+1) (d c hc A U p α)=
      OpenEuclideanForms.d (Open.domain A U j) (Open.chartEquiv A U j hU p α) := by
  apply OpenEuclideanForms.ext_of_eqOn (Open.domain A U j)
  intro y hy
  change Open.chartToOpen A U j (d c hc A U p α) y=
    OpenEuclideanForms.d (Open.domain A U j) (Open.chartToOpen A U j α) y
  rw [Open.chartToOpen_apply A U j _ hy,d,
    Open.d_coordinate A (c.nativePrimalConnection hc A) U α j hy,c.nativePrimal_localD,
    OpenEuclideanForms.d_apply_mem _ _ hy]
  exact (OpenEuclideanForms.pack_eventuallyEq (Open.domain A U j) _ (α.property.1 j) hy).extDeriv_eq.symm

def chartCohomologyEquiv (p : ℕ) : Cohomology c hc A U p ≃ₗ[ℂ]
    OpenDeRham.Cohomology (F := Fin r → ℂ) (Open.domain A U j) p :=
  NonnegativeCohomology.cohomologyEquiv (d c hc A U) (d_square c hc A U)
    (OpenDeRham.d (F := Fin r → ℂ) (Open.domain A U j))
    (fun _ ↦ OpenEuclideanForms.d_square (Open.domain A U j))
    (Open.chartEquiv A U j hU) (chartEquiv_d c hc A U j hU) p

variable [ContractibleSpace U]

include hU in
theorem chart_contractible_primitive (p : ℕ) (α : Open.Space A U (p+1))
    (hα : d c hc A U (p+1) α=0) :
    ∃ β : Open.Space A U p,d c hc A U p β=α := by
  let : ContractibleSpace (Open.domain A U j) := (chartHomeomorph c hc A U j hU).symm.contractibleSpace
  have he : OpenEuclideanForms.d (Open.domain A U j) (Open.chartEquiv A U j hU (p+1) α)=0 := by
    rw [← chartEquiv_d c hc A U j hU,hα,map_zero]
  obtain ⟨β,hβ⟩ := OpenEuclideanForms.contractible_primitive (Open.domain A U j) _ he
  refine ⟨(Open.chartEquiv A U j hU p).symm β,?_⟩
  apply (Open.chartEquiv A U j hU (p+1)).injective
  rw [chartEquiv_d,LinearEquiv.apply_symm_apply,hβ]

include hU in
theorem chart_contractible_positive (p : ℕ) : Subsingleton (Cohomology c hc A U (p+1)) := by
  let : ContractibleSpace (Open.domain A U j) := (chartHomeomorph c hc A U j hU).symm.contractibleSpace
  let : Subsingleton (OpenDeRham.Cohomology (F := Fin r → ℂ) (Open.domain A U j) (p+1)) :=
    OpenEuclideanForms.contractible_positive_cohomology (Open.domain A U j)
  have e := chartCohomologyEquiv c hc A U j hU (p+1)
  exact e.injective.subsingleton

end ANNS.NativeOpenFlat
