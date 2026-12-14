module

public import ANNS.ChapterI.NativeOpenChartPoincare
public import ANNS.ChapterI.DiffeomorphicCubeDeRham

/-! # Local ordinary flat cohomology in an adapted cube chart -/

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

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)

    (ht : Open.domain A U j=CompactCube.standardDomain n)

include ht in
omit [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem cube_domain_connected : IsPreconnected (Open.domain A U j : Set (Fin n → ℝ)) := by
  rw [ht]
  exact (CompactCube.standardDomain_convex n).isPreconnected

include ht in
omit [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem cube_half_mem : (fun _ : Fin n ↦ (1/2 : ℝ)) ∈ Open.domain A U j := by
  rw [ht]
  intro i
  constructor <;> norm_num

def cubeOrdinaryZeroEquiv : Cohomology c hc A U 0 ≃ₗ[ℂ] (Fin r → ℂ) :=
  (chartCohomologyEquiv c hc A U j hU 0).trans
    ((OpenDeRham.zeroEquiv (Open.domain A U j)).trans
      (OpenEuclideanForms.zeroEquiv (Open.domain A U j) (cube_domain_connected c hc A U j ht)
        (fun _ ↦ 1/2) (cube_half_mem c hc A U j ht)))

include hU ht in
theorem cubeOrdinary_positive (p : ℕ) : Subsingleton (Cohomology c hc A U (p+1)) := by
  let : ContractibleSpace (Open.domain A U j) := by
    rw [ht]
    exact CompactCube.standardDomain_contractible n
  let : ContractibleSpace U := (chartHomeomorph c hc A U j hU).contractibleSpace
  exact chart_contractible_positive c hc A U j hU p

local instance cubePrimalGroup : ∀ p,AddCommGroup (Open.Space A U p) := fun _ ↦ inferInstance
local instance cubePrimalModule : ∀ p,Module ℂ (Open.Space A U p) := fun _ ↦ inferInstance

theorem cube_closed_zero_constant (η : NonnegativeCohomology.cycles (d c hc A U) 0) :
    Open.chartToOpen A U j η.val=OpenEuclideanForms.constantForm (Open.domain A U j)
      (cubeOrdinaryZeroEquiv c hc A U j hU ht (NonnegativeCohomology.classOf _ (d_square c hc A U) 0 η)) := by
  let θ : OpenEuclideanForms.ZeroCohomology (F := Fin r → ℂ) (Open.domain A U j) :=
    ⟨Open.chartToOpen A U j η.val,by
      change OpenEuclideanForms.d (Open.domain A U j) (Open.chartEquiv A U j hU 0 η.val)=0
      rw [← chartEquiv_d c hc A U j hU,show d c hc A U 0 η.val=0 from η.property,map_zero]⟩
  have he := congrArg Subtype.val
    ((OpenEuclideanForms.zeroEquiv (Open.domain A U j) (cube_domain_connected c hc A U j ht)
      (fun _ ↦ 1/2) (cube_half_mem c hc A U j ht)).symm_apply_apply θ)
  exact he.symm

end ANNS.NativeOpenFlat
