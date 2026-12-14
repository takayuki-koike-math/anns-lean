module

public import ANNS.ChapterI.NativeIntegrationEmpty
public import ANNS.ChapterI.FiniteCoverInduction
public import ANNS.ChapterI.NativeOpenCubeIntegration
public import ANNS.ChapterI.NativeIntegrationGlobalRepresentatives
public import ANNS.ChapterI.NativeCurrentMayerVietorisEndpoint
public import Mathlib.Algebra.FiveLemma
public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeFlatQuotientNaturality
public import ANNS.ChapterI.NativeSignedQuotientNaturality
public import ANNS.ChapterI.NativeSignedHomologyRepresentatives
public import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
public import ANNS.ChapterI.NativeSignedMayerVietorisQuotients

/-! # I.8.53: intrinsic flat integration on a finite adapted cube cover

All nonempty finite intersections are either empty or are actual adapted
cube charts. Binary Mayer-Vietoris comparison and finite-cover induction
then give bijectivity of the actual intrinsic integral. The ambient flat
bundle is allowed to be nontrivial. Existence of such a cover is a separate
geometric problem; contractibility alone is not substituted for a cube chart.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance integrationFiniteCoverDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationFiniteCoverDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationFiniteCoverDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationFiniteCoverDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance integrationFiniteCoverDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationFiniteCoverDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationFiniteCoverDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationFiniteCoverDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance integrationFiniteCoverDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance integrationFiniteCoverDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance integrationFiniteCoverDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance integrationFiniteCoverDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance integrationFiniteCoverDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module


local instance integrationFiniteCoverFlatGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.addCommGroup _
local instance integrationFiniteCoverFlatModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.module _
local instance integrationFiniteCoverCurrentGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.addCommGroup _
local instance integrationFiniteCoverCurrentModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.module _



def HasCubeChart (U : Opens M) : Prop :=
  ∃ j : A.Index, (U : Set M) ⊆ (A.chart j).source ∧
    Primal.Open.domain A U j=CompactCube.standardDomain n

theorem comparisonOn_cube (U : Opens M) (hU : HasCubeChart c hc A U) :
    ComparisonOn c hc A O K U := by
  obtain ⟨j,hj,ht⟩ := hU
  exact fun p q h ↦ cubeCohomologyMap_bijective c hc A O K U j hj ht p q h

theorem comparisonOn_finset {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s → ComparisonOn c hc A O K (t.inf U)) :
    ComparisonOn c hc A O K (s.sup U) :=
  FiniteCoverInduction.finite_union (ComparisonOn c hc A O K)
    (comparisonOn_bot c hc A O K) (comparisonOn_union c hc A O K) s U hgood

theorem comparisonOn_finite_cube_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) :
    ComparisonOn c hc A O K (s.sup U) := by
  apply comparisonOn_finset c hc A O K s U
  intro t ht hs
  rcases hgood t ht hs with he | he
  · rw [he]
    exact comparisonOn_bot c hc A O K
  · exact comparisonOn_cube c hc A O K (t.inf U) he

def finiteCubeIntegrationEquiv {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U))
    (p q : ℕ) (h : p+q=n) : NativeOpenFlat.Cohomology c hc A (s.sup U) p ≃ₗ[ℂ]
      NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) (s.sup U) q :=
  LinearEquiv.ofBijective (cohomologyMap c hc A O K (s.sup U) p q h)
    (comparisonOn_finite_cube_cover c hc A O K s U hgood p q h)

theorem finiteCubeIntegrationEquiv_apply {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U))
    (p q : ℕ) (h : p+q=n) (a : NativeOpenFlat.Cohomology c hc A (s.sup U) p) :
    finiteCubeIntegrationEquiv c hc A O K s U hgood p q h a=
      cohomologyMap c hc A O K (s.sup U) p q h a := rfl

theorem globalCohomologyMap_bijective (htop : ComparisonOn c hc A O K ⊤)
    (p q : ℕ) (h : p+q=n) : Function.Bijective (globalCohomologyMap c hc A O K p q h) :=
  (NativeOpenCurrents.topCohomologyEquiv A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) K q).bijective.comp
    ((htop p q h).comp (NativeOpenFlat.topCohomologyEquiv c hc A p).symm.bijective)

theorem globalCohomologyMap_finite_cube_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) : Function.Bijective (globalCohomologyMap c hc A O K p q h) := by
  apply globalCohomologyMap_bijective c hc A O K
  rw [← hcover]
  exact comparisonOn_finite_cube_cover c hc A O K s U hgood

def globalFiniteCubeIntegrationEquiv {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K q :=
  LinearEquiv.ofBijective (globalCohomologyMap c hc A O K p q h)
    (globalCohomologyMap_finite_cube_cover c hc A O K s U hgood hcover p q h)

theorem globalFiniteCubeIntegrationEquiv_apply {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) (a : FlatPrimalDeRham.Cohomology c hc A p) :
    globalFiniteCubeIntegrationEquiv c hc A O K s U hgood hcover p q h a=
      globalCohomologyMap c hc A O K p q h a := rfl

end ANNS.NativeFixedIntegration
