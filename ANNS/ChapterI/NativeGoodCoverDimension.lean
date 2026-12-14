module

public import ANNS.ChapterI.NativeFiniteCoverDimension
public import ANNS.ChapterI.NativeChartSingularComparison
public import ANNS.ChapterI.ExactFiniteDimensional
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

/-! # Finite dimensionality needs contractible adapted intersections

Unlike the current integration calculation, ordinary finite dimensionality
only uses the proved Poincare lemma on topologically contractible charts.
It does not require chart images to be cubes or assume cohomology finiteness.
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

local instance goodCoverDimensionDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance goodCoverDimensionDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance goodCoverDimensionDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance goodCoverDimensionDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance goodCoverDimensionDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance goodCoverDimensionDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance goodCoverDimensionDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance goodCoverDimensionDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance goodCoverDimensionDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance goodCoverDimensionDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance goodCoverDimensionDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance goodCoverDimensionDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance goodCoverDimensionDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module


local instance goodCoverDimensionFlatGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.addCommGroup _
local instance goodCoverDimensionFlatModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.module _
local instance goodCoverDimensionCurrentGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.addCommGroup _
local instance goodCoverDimensionCurrentModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.module _





def HasContractibleChart (U : Opens M) : Prop :=
  ∃ j : A.Index, (U : Set M) ⊆ (A.chart j).source ∧ ContractibleSpace U

omit [T2Space M] [SigmaCompactSpace M] in
theorem finiteOn_contractible_chart (U : Opens M) (hU : HasContractibleChart c hc A U) :
    FiniteOn c hc A U := by
  obtain ⟨j,hj,hcU⟩ := hU
  let := hcU
  let x : U := Classical.choice (inferInstance : Nonempty U)
  intro p
  cases p with
  | zero =>
    exact FiniteDimensional.of_injective (NativeOpenFlat.chartZeroEquiv c hc A U j hj x).toLinearMap
      (NativeOpenFlat.chartZeroEquiv c hc A U j hj x).injective
  | succ p =>
    let : Subsingleton (NativeOpenFlat.Cohomology c hc A U (p+1)) :=
      NativeOpenFlat.chart_contractible_positive c hc A U j hj p
    infer_instance

theorem finiteOn_good_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasContractibleChart c hc A (t.inf U)) : FiniteOn c hc A (s.sup U) := by
  apply finiteOn_finset c hc A s U
  intro t ht hs
  rcases hgood t ht hs with he | he
  · rw [he]
    exact finiteOn_bot c hc A
  · exact finiteOn_contractible_chart c hc A (t.inf U) he

theorem global_finite_good_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasContractibleChart c hc A (t.inf U)) (hcover : s.sup U=⊤) (p : ℕ) :
    FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p) := by
  have hf := finiteOn_good_cover c hc A s U hgood
  rw [hcover] at hf
  let := hf p
  exact FiniteDimensional.of_surjective (NativeOpenFlat.topCohomologyEquiv c hc A p).toLinearMap
    (NativeOpenFlat.topCohomologyEquiv c hc A p).surjective

omit [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem finite_intersection_good {κ : Type*} (U : κ → Opens M)
    (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hgood : ∀ t : Finset κ,t.Nonempty → ((t.inf U : Opens M) : Set M).Nonempty →
      ContractibleSpace (t.inf U : Opens M))
    (t : Finset κ) (ht : t.Nonempty) :
    t.inf U=⊥ ∨ HasContractibleChart c hc A (t.inf U) := by
  classical
  by_cases he : ((t.inf U : Opens M) : Set M).Nonempty
  · obtain ⟨i,hi⟩ := ht
    exact Or.inr ⟨j i,fun _ hx ↦ hj i ((show t.inf U ≤ U i from Finset.inf_le hi) hx),
      hgood t ⟨i,hi⟩ he⟩
  · left
    apply Opens.ext
    exact Set.not_nonempty_iff_eq_empty.mp he

end ANNS.NativeFixedIntegration
