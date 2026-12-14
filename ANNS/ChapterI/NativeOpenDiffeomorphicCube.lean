module

public import ANNS.ChapterI.LocalDiffeomorphismCurrents
public import ANNS.ChapterI.NativeOpenCubeCurrents
public import ANNS.ChapterI.NativeOpenCubeOrdinary

/-! # Native flat cohomology in a chart diffeomorphic to a cube

The coordinate image may be any open domain admitting the displayed local
diffeomorphism to the cube. The ambient flat bundle may be nontrivial.
Both ordinary forms and LF currents use their actual complexes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    (e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hs : LocalDiffeomorphism.source e=Open.domain A U j)
    (ht : LocalDiffeomorphism.target e=CompactCube.standardDomain n)

local instance diffeoCubePrimalGroup : ∀ p,AddCommGroup (Open.Space A U p) := fun _ ↦ inferInstance
local instance diffeoCubePrimalModule : ∀ p,Module ℂ (Open.Space A U p) := fun _ ↦ inferInstance
local instance diffeoCubeCyclesGroup (p : ℕ) : AddCommGroup (NonnegativeCohomology.cycles (d c hc A U) p) :=
  (NonnegativeCohomology.cycles (d c hc A U) p).addCommGroup
local instance diffeoCubeCyclesModule (p : ℕ) : Module ℂ (NonnegativeCohomology.cycles (d c hc A U) p) :=
  (NonnegativeCohomology.cycles (d c hc A U) p).module

def diffeomorphicCubeOrdinaryEquiv (p : ℕ) : Cohomology c hc A U p ≃ₗ[ℂ]
    OpenDeRham.Cohomology (F := Fin r → ℂ) (CompactCube.standardDomain n) p := by
  have t := (LocalDiffeomorphism.openCohomologyEquiv (F := Fin r → ℂ) e he hi p).symm
  rw [hs,ht] at t
  exact (chartCohomologyEquiv c hc A U j hU p).trans t

def diffeomorphicCubeZeroEquiv : Cohomology c hc A U 0 ≃ₗ[ℂ] (Fin r → ℂ) :=
  (diffeomorphicCubeOrdinaryEquiv c hc A U j hU e he hi hs ht 0).trans
    ((OpenDeRham.zeroEquiv (CompactCube.standardDomain n)).trans
      (OpenEuclideanForms.zeroEquiv (CompactCube.standardDomain n)
        (CompactCube.standardDomain_convex n).isPreconnected (fun _ ↦ 1/2)
        (fun _ ↦ by constructor <;> norm_num)))

include hU he hi hs ht in
omit [T2Space M] in
theorem diffeomorphicCube_positive (p : ℕ) : Subsingleton (Cohomology c hc A U (p+1)) := by
  let : ContractibleSpace (CompactCube.standardDomain n) := CompactCube.standardDomain_contractible n
  let : Subsingleton (OpenDeRham.Cohomology (F := Fin r → ℂ) (CompactCube.standardDomain n) (p+1)) :=
    OpenEuclideanForms.contractible_positive_cohomology (CompactCube.standardDomain n)
  exact (diffeomorphicCubeOrdinaryEquiv c hc A U j hU e he hi hs ht (p+1)).injective.subsingleton

def diffeomorphicCubeCurrentEquiv (p : ℕ) :
    NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U p ≃ₗ[ℂ]
      EuclideanCurrents.Cohomology (F := (Fin r → ℂ) →L[ℂ] ℂ) (CompactCube.standardDomain n) p := by
  have t := LocalDiffeomorphism.currentCohomologyEquiv (F := (Fin r → ℂ) →L[ℂ] ℂ) e he hi p
  rw [hs,ht] at t
  exact (OpenChart.currentCohomologyEquiv A U j hU (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) p).trans t

def diffeomorphicCubeTopEquiv :
    NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U n ≃ₗ[ℂ]
      (Fin r → ℂ) :=
  (diffeomorphicCubeCurrentEquiv c hc A U j hU e he hi hs ht n).trans
    ((CompactCube.Coefficients.standardCubeTopEquiv ((Fin r → ℂ) →L[ℂ] ℂ) n).trans
      (FiniteCoefficientCurrents.canonicalBidualEquiv r).symm)

include hU he hi hs ht in
theorem diffeomorphicCube_off_top (p : ℕ) (hp : p ≠ n) :
    Subsingleton (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U p) := by
  let : Subsingleton (EuclideanCurrents.Cohomology (F := (Fin r → ℂ) →L[ℂ] ℂ) (CompactCube.standardDomain n) p) :=
    EuclideanCurrents.standardCube_off_top n p hp
  exact (diffeomorphicCubeCurrentEquiv c hc A U j hU e he hi hs ht p).injective.subsingleton

end ANNS.NativeOpenFlat
